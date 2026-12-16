-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8682_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:54:29.869798+00:00
-- url     : https://prove2.me/submissions/cb6de65e-9f23-48c1-9b69-cf88628cb4c9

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
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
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
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842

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

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

omit fit hm hL in
private theorem ec83087_4450_1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_747 (ec83087_4450_1_1187 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_747 (ec83087_4450_1_549 p) (ec83087_4450_1_1187 p L m ν) (ec83087_4450_1_1193 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_741 (ec83087_4450_1_1185 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_741 (ec83087_4450_1_616 p) (ec83087_4450_1_1185 p L m ν) (ec83087_4450_1_1213 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_735 (ec83087_4450_1_1182 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_735 (ec83087_4450_1_516 p L m ν) (ec83087_4450_1_1182 p L m ν) (ec83087_4450_1_1227 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_733 (ec83087_4450_1_1181 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_733 (ec83087_4450_1_669 p) (ec83087_4450_1_1181 p L m ν) (ec83087_4450_1_1267 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_723 (ec83087_4450_1_1178 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν) (ec83087_4450_1_1303 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_715 (ec83087_4450_1_1173 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_715 (ec83087_4450_1_861 p) (ec83087_4450_1_1173 p L m ν) (ec83087_4450_1_1341 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_706 (ec83087_4450_1_1170 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_706 (ec83087_4450_1_149 p) (ec83087_4450_1_1170 p L m ν) (ec83087_4450_1_1362 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_699 (ec83087_4450_1_1169 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_699 (ec83087_4450_1_539 p L m ν) (ec83087_4450_1_1169 p L m ν) (ec83087_4450_1_1386 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_687 (ec83087_4450_1_1168 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_687 (ec83087_4450_1_425 p) (ec83087_4450_1_1168 p L m ν) (ec83087_4450_1_1399 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_661 (ec83087_4450_1_1165 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_661 (ec83087_4450_1_44 p) (ec83087_4450_1_1165 p L m ν) (ec83087_4450_1_1414 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_648 (ec83087_4450_1_1161 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_648 (ec83087_4450_1_43 p) (ec83087_4450_1_1161 p L m ν) (ec83087_4450_1_1427 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_634 (ec83087_4450_1_1160 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_634 (ec83087_4450_1_422 p) (ec83087_4450_1_1160 p L m ν) (ec83087_4450_1_1435 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_624 (ec83087_4450_1_1157 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_624 (ec83087_4450_1_430 p) (ec83087_4450_1_1157 p L m ν) (ec83087_4450_1_1445 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_611 (ec83087_4450_1_1155 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_611 (ec83087_4450_1_459 p) (ec83087_4450_1_1155 p L m ν) (ec83087_4450_1_1456 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_604 (ec83087_4450_1_1153 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_604 (ec83087_4450_1_434 p) (ec83087_4450_1_1153 p L m ν) (ec83087_4450_1_1465 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_587 (ec83087_4450_1_1137 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_587 (ec83087_4450_1_467 p) (ec83087_4450_1_1137 p L m ν) (ec83087_4450_1_1474 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_574 (ec83087_4450_1_1129 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_574 (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_1129 p L m ν) (ec83087_4450_1_1479 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_561 (ec83087_4450_1_1126 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_561 (ec83087_4450_1_393 p) (ec83087_4450_1_1126 p L m ν) (ec83087_4450_1_1485 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_541 (ec83087_4450_1_1123 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_541 (ec83087_4450_1_92 ν) (ec83087_4450_1_1123 p L m ν) (ec83087_4450_1_1493 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_532 (ec83087_4450_1_1118 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_532 (ec83087_4450_1_108 m) (ec83087_4450_1_1118 p L m ν) (ec83087_4450_1_1497 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_523 (ec83087_4450_1_1114 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_523 (ec83087_4450_1_383 m ν) (ec83087_4450_1_1114 p L m ν) (ec83087_4450_1_1507 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_508 (ec83087_4450_1_1107 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_508 (ec83087_4450_1_418 p) (ec83087_4450_1_1107 p L m ν) (ec83087_4450_1_1515 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_496 (ec83087_4450_1_1103 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_496 (ec83087_4450_1_351 p L) (ec83087_4450_1_1103 p L m ν) (ec83087_4450_1_1522 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_480 (ec83087_4450_1_1098 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50)) (Nat.mul (nat_lit 256) ec83087_4450_1_837) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν ec83087_4450_1_50 ec83087_4450_1_837 (nat_lit 256) (ec83087_4450_1_1536 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_458 (ec83087_4450_1_1086 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_458) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) ec83087_4450_1_788 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1201 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) ec83087_4450_1_848 ec83087_4450_1_788 (ec83087_4450_1_1541 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_4450_1_47) (Nat.mul (nat_lit 2) ec83087_4450_1_834) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν ec83087_4450_1_47 ec83087_4450_1_834 (nat_lit 2) (ec83087_4450_1_1543 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_444 (ec83087_4450_1_1079 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_444 (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_1079 p) (ec83087_4450_1_1542 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_50 ec83087_4450_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) (Nat.add ec83087_4450_1_839 ec83087_4450_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν ec83087_4450_1_121 ec83087_4450_1_50 ec83087_4450_1_839 ec83087_4450_1_840 (ec83087_4450_1_1547 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_421 (ec83087_4450_1_1062 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_421 (ec83087_4450_1_452 p) (ec83087_4450_1_1062 p) (ec83087_4450_1_1551 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_397 (ec83087_4450_1_1054 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_387 (ec83087_4450_1_1023 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_990 → @Eq Real ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_815 ec83087_4450_1_990 (ec83087_4450_1_1561 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_364 (ec83087_4450_1_969 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_364 (ec83087_4450_1_645 p) (ec83087_4450_1_969 p) (ec83087_4450_1_1565 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_321 (ec83087_4450_1_953 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_321 (ec83087_4450_1_145 p) (ec83087_4450_1_953 p) (ec83087_4450_1_1573 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_283 (ec83087_4450_1_872 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_283 (ec83087_4450_1_454 p) (ec83087_4450_1_872 p) (ec83087_4450_1_1579 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_245 (ec83087_4450_1_830 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_245 (ec83087_4450_1_153 p) (ec83087_4450_1_830 p) (ec83087_4450_1_1591 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_132 (ec83087_4450_1_720 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_132 (ec83087_4450_1_450 p) (ec83087_4450_1_720 p) (ec83087_4450_1_1596 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_63 ec83087_4450_1_423 (ec83087_4450_1_543 p) (ec83087_4450_1_1606 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) (Nat.mul (nat_lit 406) ec83087_4450_1_784) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν ec83087_4450_1_423 ec83087_4450_1_784 (nat_lit 406) (ec83087_4450_1_1615 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) (Nat.add ec83087_4450_1_839 ec83087_4450_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1552 p L m ν (ec83087_4450_1_1537 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1546 p L m ν (ec83087_4450_1_1623 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1698 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_1732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1568 p L m ν (ec83087_4450_1_1679 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1732 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
private theorem ec83087_5791_1_151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5791_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_205 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_941 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_954 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_222 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_966 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  ec83087_5791_1_954.2

omit fit hP hm hL in
private theorem ec83087_5791_1_967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_250 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_965 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_967 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_422 p ec83087_5791_1_208 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LE.le Real Real.instLE (ec83087_5791_1_248 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_248 p) ec83087_5791_1_163 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_422 p ec83087_5791_1_197 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1183 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1184 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1182 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1255 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1255 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1255 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1255 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (@LE.le Real Real.instLE (ec83087_5791_1_1255 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5791_1_1255 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1255 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1312 p).1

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
private theorem ec83087_5791_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1546 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec83087_5791_1_1270) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec83087_5791_1_280)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5791_1_1270 ec83087_5791_1_280 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

omit fit hP hm hL in
private theorem ec83087_5791_1_1709 :
    ∀ (m : Nat) (t : Int), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)

omit fit hP hm hL in
private theorem ec83087_5791_1_1853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1614 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LE.le Real Real.instLE (ec83087_5791_1_1614 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_1614 p) ec83087_5791_1_197 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1614 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1853 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_2043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1992 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1992 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1992 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1992 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (@LE.le Real Real.instLE (ec83087_5791_1_1992 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5791_1_1992 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1992 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_2043 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_2882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_5791_1_1627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_5791_1_1318 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5791_1_1627 p) (ec83087_5791_1_1318 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5791_1_280 (ec83087_5791_1_1318 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit fit hP hm hL in
private theorem ec83087_5791_1_3700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1318 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_5791_1_1627 p) (ec83087_5791_1_1318 p) (ec83087_5791_1_2882 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1526 m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1526 m) y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5313 p m ν t (ec83087_5791_1_1526 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_5325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_280 ec83087_5791_1_2665 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_2665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5316 p m ν t ec83087_5791_1_280 ec83087_5791_1_2665

omit fit hP hm hL in
private theorem ec83087_5791_1_5327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_1289 ec83087_5791_1_2775 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_1289) (Nat.mul n ec83087_5791_1_2775) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5316 p m ν t ec83087_5791_1_1289 ec83087_5791_1_2775

omit fit hP hm hL in
private theorem ec83087_5791_1_5382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2546 (ec83087_5791_1_5268 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2546 (ec83087_5791_1_1308 p) (ec83087_5791_1_5268 p m ν t) (ec83087_5791_1_5312 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_5348 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_5369 t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_5348 ec83087_5791_1_5369) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_5348 ec83087_5791_1_5369

omit fit hP hm hL in
private theorem ec83087_5791_1_5494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_5348 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_5369 t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_5348 ec83087_5791_1_5369) (Bool.or Bool.true t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5493 p m ν t Bool.true

omit fit hP hm hL in
private theorem ec83087_5791_1_5495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_5348 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_5369 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_5348 ec83087_5791_1_5369) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5494 p m ν t Bool.true

omit fit hP hm hL in
private theorem ec83087_5791_1_5510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2488 (ec83087_5791_1_5258 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2488 (ec83087_5791_1_1601 p) (ec83087_5791_1_5258 p m ν t) (ec83087_5791_1_5382 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2446 (ec83087_5791_1_5236 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2446 (ec83087_5791_1_1672 p) (ec83087_5791_1_5236 p m ν t) (ec83087_5791_1_5510 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_2446) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_2446 (ec83087_5791_1_1672 p) (ec83087_5791_1_5236 p m ν t) (ec83087_5791_1_5510 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1672 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_2446) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_2446 (ec83087_5791_1_1672 p) (ec83087_5791_1_5236 p m ν t) (ec83087_5791_1_5510 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_1672 p))) (Nat.mul (nat_lit 2) ec83087_5791_1_3672) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5320 p m ν t (ec83087_5791_1_1672 p) ec83087_5791_1_3672 (nat_lit 2) (ec83087_5791_1_5635 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2409 (ec83087_5791_1_5223 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2409 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5223 p m ν t) (ec83087_5791_1_5633 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_2035 p) ec83087_5791_1_2911 → @Eq Real (ec83087_5791_1_2035 p) (ec83087_5791_1_1721 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3684 ec83087_5791_1_2911) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5315 p m ν t (ec83087_5791_1_1721 p) (ec83087_5791_1_2035 p) ec83087_5791_1_3684 ec83087_5791_1_2911 (ec83087_5791_1_5718 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2369 (ec83087_5791_1_5181 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2369 (ec83087_5791_1_1928 p) (ec83087_5791_1_5181 p m ν t) (ec83087_5791_1_5807 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2303 (ec83087_5791_1_5171 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2303 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5171 p m ν t) (ec83087_5791_1_5935 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2103 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_2278) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_2278 (ec83087_5791_1_2103 p) (ec83087_5791_1_5155 p m ν t) (ec83087_5791_1_6095 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2278 (ec83087_5791_1_5155 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2278 (ec83087_5791_1_2103 p) (ec83087_5791_1_5155 p m ν t) (ec83087_5791_1_6095 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_2054 p) ec83087_5791_1_2912 → @Eq Real (ec83087_5791_1_2103 p) (ec83087_5791_1_2054 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3541 ec83087_5791_1_2912) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5321 p m ν t (ec83087_5791_1_2103 p) (ec83087_5791_1_2054 p) ec83087_5791_1_3541 ec83087_5791_1_2912 (ec83087_5791_1_6273 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2231 (ec83087_5791_1_5144 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2231 (ec83087_5791_1_1972 p) (ec83087_5791_1_5144 p m ν t) (ec83087_5791_1_6274 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2205 (ec83087_5791_1_5113 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2205 (ec83087_5791_1_3169 p) (ec83087_5791_1_5113 p m ν t) (ec83087_5791_1_6438 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2119 (ec83087_5791_1_5084 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2119 (ec83087_5791_1_362 p) (ec83087_5791_1_5084 p m ν t) (ec83087_5791_1_6541 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2087 (ec83087_5791_1_5071 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2087 (ec83087_5791_1_262 m) (ec83087_5791_1_5071 p m ν t) (ec83087_5791_1_6628 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_2034) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_2034 (ec83087_5791_1_157 p) (ec83087_5791_1_5047 p m ν t) (ec83087_5791_1_6700 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_2034) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_2034 (ec83087_5791_1_157 p) (ec83087_5791_1_5047 p m ν t) (ec83087_5791_1_6700 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2034 (ec83087_5791_1_5047 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2034 (ec83087_5791_1_157 p) (ec83087_5791_1_5047 p m ν t) (ec83087_5791_1_6700 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5791_1_157 p)) (Nat.mul (nat_lit 80) ec83087_5791_1_3446) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5316 p m ν t (ec83087_5791_1_157 p) ec83087_5791_1_3446 (nat_lit 80) (ec83087_5791_1_6786 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 150) (ec83087_5791_1_157 p))) (Nat.mul (nat_lit 150) ec83087_5791_1_3447) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5320 p m ν t (ec83087_5791_1_157 p) ec83087_5791_1_3447 (nat_lit 150) (ec83087_5791_1_6785 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1980 (ec83087_5791_1_4976 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1980 (ec83087_5791_1_1315 p) (ec83087_5791_1_4976 p m ν t) (ec83087_5791_1_6787 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1315 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1980 (ec83087_5791_1_1315 p) (ec83087_5791_1_4976 p m ν t) (ec83087_5791_1_6787 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1308 p) ec83087_5791_1_3703 → @Eq Real (ec83087_5791_1_1308 p) (ec83087_5791_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3464 ec83087_5791_1_3703) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5315 p m ν t (ec83087_5791_1_282 p) (ec83087_5791_1_1308 p) ec83087_5791_1_3464 ec83087_5791_1_3703 (ec83087_5791_1_6846 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1417 p) ec83087_5791_1_3334 → @Eq Real (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3420 ec83087_5791_1_3334) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5315 p m ν t (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) ec83087_5791_1_3420 ec83087_5791_1_3334 (ec83087_5791_1_6874 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1526 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1955) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1955 (ec83087_5791_1_1526 m) (ec83087_5791_1_4959 p m ν t) (ec83087_5791_1_6873 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1955 (ec83087_5791_1_4959 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1955 (ec83087_5791_1_1526 m) (ec83087_5791_1_4959 p m ν t) (ec83087_5791_1_6873 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_457 t) ec83087_5791_1_3158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)) (Nat.add ec83087_5791_1_3376 ec83087_5791_1_3158) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5324 p m ν t (ec83087_5791_1_457 t) ec83087_5791_1_3376 ec83087_5791_1_3158 (ec83087_5791_1_6944 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1912 (ec83087_5791_1_4919 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1912 (ec83087_5791_1_1417 p) (ec83087_5791_1_4919 p m ν t) (ec83087_5791_1_6945 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1912) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1912 (ec83087_5791_1_1417 p) (ec83087_5791_1_4919 p m ν t) (ec83087_5791_1_6945 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1308 p) (ec83087_5791_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3464 ec83087_5791_1_3703) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6914 p m ν t (ec83087_5791_1_5309 p m ν t ec83087_5791_1_2546 (ec83087_5791_1_1308 p) (ec83087_5791_1_5268 p m ν t) (ec83087_5791_1_5312 p m ν t))

omit fit hP hm hL in
private theorem ec83087_5791_1_7030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3464 ec83087_5791_1_3703) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7029 p m ν t (ec83087_5791_1_1103 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1866 (ec83087_5791_1_4902 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1866 (ec83087_5791_1_1316 p) (ec83087_5791_1_4902 p m ν t) (ec83087_5791_1_7003 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1316 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1866 (ec83087_5791_1_1316 p) (ec83087_5791_1_4902 p m ν t) (ec83087_5791_1_7003 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4314) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4314 Bool.false (nat_lit 644245094399) (ec83087_5791_1_7030 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1418 p) ec83087_5791_1_3253 → @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3318 ec83087_5791_1_3253) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5315 p m ν t (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) ec83087_5791_1_3318 ec83087_5791_1_3253 (ec83087_5791_1_7067 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1828 (ec83087_5791_1_4891 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1828 (ec83087_5791_1_289 ν) (ec83087_5791_1_4891 p m t) (ec83087_5791_1_7066 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_3930 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4322 ec83087_5791_1_3930) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4322 ec83087_5791_1_3930 Bool.false Bool.false (ec83087_5791_1_7085 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1777 (ec83087_5791_1_4872 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1777 (ec83087_5791_1_1418 p) (ec83087_5791_1_4872 p m t) (ec83087_5791_1_7137 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1777) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1777 (ec83087_5791_1_1418 p) (ec83087_5791_1_4872 p m t) (ec83087_5791_1_7137 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1722 (ec83087_5791_1_4847 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1722 (ec83087_5791_1_1301 p) (ec83087_5791_1_4847 p m t) (ec83087_5791_1_7205 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1301 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1722) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1722 (ec83087_5791_1_1301 p) (ec83087_5791_1_4847 p m t) (ec83087_5791_1_7205 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1301 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1722) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1722 (ec83087_5791_1_1301 p) (ec83087_5791_1_4847 p m t) (ec83087_5791_1_7205 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1301 p))) ec83087_5791_1_3225 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5314 p m ν t (ec83087_5791_1_1301 p) ec83087_5791_1_3225 (ec83087_5791_1_7254 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_267 p) ec83087_5791_1_3467 → @Eq Real (ec83087_5791_1_1301 p) (ec83087_5791_1_267 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3236 ec83087_5791_1_3467) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5321 p m ν t (ec83087_5791_1_1301 p) (ec83087_5791_1_267 p) ec83087_5791_1_3236 ec83087_5791_1_3467 (ec83087_5791_1_7253 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1664) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1664 ec83087_5791_1_142 (ec83087_5791_1_4828 p m t) (ec83087_5791_1_7252 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1664 (ec83087_5791_1_4828 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1664 ec83087_5791_1_142 (ec83087_5791_1_4828 p m t) (ec83087_5791_1_7252 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_142) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1664) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1664 ec83087_5791_1_142 (ec83087_5791_1_4828 p m t) (ec83087_5791_1_7252 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1383 p) ec83087_5791_1_3008 → @Eq Real (ec83087_5791_1_1383 p) (ec83087_5791_1_1320 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3225 ec83087_5791_1_3008) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5315 p m ν t (ec83087_5791_1_1320 p) (ec83087_5791_1_1383 p) ec83087_5791_1_3225 ec83087_5791_1_3008 (ec83087_5791_1_7288 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5791_1_142)) (Nat.mul (nat_lit 256) ec83087_5791_1_3200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5320 p m ν t ec83087_5791_1_142 ec83087_5791_1_3200 (nat_lit 256) (ec83087_5791_1_7300 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1642) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1642 ec83087_5791_1_146 (ec83087_5791_1_4805 p m t) (ec83087_5791_1_7299 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1642) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1642 ec83087_5791_1_146 (ec83087_5791_1_4805 p m t) (ec83087_5791_1_7299 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1642 (ec83087_5791_1_4805 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1642 ec83087_5791_1_146 (ec83087_5791_1_4805 p m t) (ec83087_5791_1_7299 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_1321 ec83087_5791_1_2807 → @LE.le Real Real.instLE ec83087_5791_1_266 ec83087_5791_1_1321 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3230 ec83087_5791_1_2807) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5318 p m ν t ec83087_5791_1_266 ec83087_5791_1_1321 ec83087_5791_1_3230 ec83087_5791_1_2807 (ec83087_5791_1_7351 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5791_1_146) (Nat.mul (nat_lit 2) ec83087_5791_1_3184) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5316 p m ν t ec83087_5791_1_146 ec83087_5791_1_3184 (nat_lit 2) (ec83087_5791_1_7354 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_1289 ec83087_5791_1_2775 → @Eq Real ec83087_5791_1_146 ec83087_5791_1_1289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3187 ec83087_5791_1_2775) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5321 p m ν t ec83087_5791_1_146 ec83087_5791_1_1289 ec83087_5791_1_3187 ec83087_5791_1_2775 (ec83087_5791_1_7353 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_457 t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1584) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1584 (ec83087_5791_1_457 t) (ec83087_5791_1_4769 p m t) (ec83087_5791_1_7355 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1584 (ec83087_5791_1_4769 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1584 (ec83087_5791_1_457 t) (ec83087_5791_1_4769 p m t) (ec83087_5791_1_7355 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_142 ec83087_5791_1_3199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_311 ec83087_5791_1_142) (Nat.add ec83087_5791_1_3209 ec83087_5791_1_3199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5313 p m ν t ec83087_5791_1_311 ec83087_5791_1_142 ec83087_5791_1_3209 ec83087_5791_1_3199 (ec83087_5791_1_7408 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1551 (ec83087_5791_1_4725 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1551 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4725 p m t) (ec83087_5791_1_7421 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1507 (ec83087_5791_1_4692 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1507 (ec83087_5791_1_144 m) (ec83087_5791_1_4692 p m t) (ec83087_5791_1_7470 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1463 (ec83087_5791_1_4621 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1463 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4621 p m t) (ec83087_5791_1_7542 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1876 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1426) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1426 (ec83087_5791_1_1876 m t) (ec83087_5791_1_4527 p m) (ec83087_5791_1_7584 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1426 (ec83087_5791_1_4527 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1426 (ec83087_5791_1_1876 m t) (ec83087_5791_1_4527 p m) (ec83087_5791_1_7584 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1383 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1369 (ec83087_5791_1_1383 p) (ec83087_5791_1_4452 p m) (ec83087_5791_1_7613 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1369 (ec83087_5791_1_4452 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1369 (ec83087_5791_1_1383 p) (ec83087_5791_1_4452 p m) (ec83087_5791_1_7613 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1383 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1369 (ec83087_5791_1_1383 p) (ec83087_5791_1_4452 p m) (ec83087_5791_1_7613 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1727 m t) ec83087_5791_1_4118 → @Eq Real (ec83087_5791_1_1876 m t) (ec83087_5791_1_1727 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3025 ec83087_5791_1_4118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5321 p m ν t (ec83087_5791_1_1876 m t) (ec83087_5791_1_1727 m t) ec83087_5791_1_3025 ec83087_5791_1_4118 (ec83087_5791_1_7611 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1672 p) ec83087_5791_1_3668 → @Eq Real (ec83087_5791_1_1672 p) (ec83087_5791_1_1383 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2992 ec83087_5791_1_3668) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5315 p m ν t (ec83087_5791_1_1383 p) (ec83087_5791_1_1672 p) ec83087_5791_1_2992 ec83087_5791_1_3668 (ec83087_5791_1_7654 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1290 (ec83087_5791_1_4402 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1290 ec83087_5791_1_150 (ec83087_5791_1_4402 p m) (ec83087_5791_1_7655 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1290) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1290 ec83087_5791_1_150 (ec83087_5791_1_4402 p m) (ec83087_5791_1_7655 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1253 (ec83087_5791_1_4328 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1253 (ec83087_5791_1_1382 p) (ec83087_5791_1_4328 p m) (ec83087_5791_1_7683 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1382 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1253) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1253 (ec83087_5791_1_1382 p) (ec83087_5791_1_4328 p m) (ec83087_5791_1_7683 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_837 ec83087_5791_1_4080 → @Eq Real ec83087_5791_1_150 ec83087_5791_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2985 ec83087_5791_1_4080) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5321 p m ν t ec83087_5791_1_150 ec83087_5791_1_837 ec83087_5791_1_2985 ec83087_5791_1_4080 (ec83087_5791_1_7684 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_706 p) ec83087_5791_1_2813 → @Eq Real (ec83087_5791_1_1382 p) (ec83087_5791_1_706 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2949 ec83087_5791_1_2813) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5321 p m ν t (ec83087_5791_1_1382 p) (ec83087_5791_1_706 p) ec83087_5791_1_2949 ec83087_5791_1_2813 (ec83087_5791_1_7729 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2035 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1219 (ec83087_5791_1_2035 p) (ec83087_5791_1_4049 p m) (ec83087_5791_1_7727 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1219 (ec83087_5791_1_4049 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1219 (ec83087_5791_1_2035 p) (ec83087_5791_1_4049 p m) (ec83087_5791_1_7727 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_2035 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1219 (ec83087_5791_1_2035 p) (ec83087_5791_1_4049 p m) (ec83087_5791_1_7727 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1159 (ec83087_5791_1_3839 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1159 (ec83087_5791_1_1574 m) (ec83087_5791_1_3839 p) (ec83087_5791_1_7765 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_363 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_995) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_995 (ec83087_5791_1_363 p) (ec83087_5791_1_3682 p) (ec83087_5791_1_7803 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_995 (ec83087_5791_1_3682 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_995 (ec83087_5791_1_363 p) (ec83087_5791_1_3682 p) (ec83087_5791_1_7803 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5791_1_363 p))) (Nat.mul (nat_lit 10000) ec83087_5791_1_2854) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5320 p m ν t (ec83087_5791_1_363 p) ec83087_5791_1_2854 (nat_lit 10000) (ec83087_5791_1_7828 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1381 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_836) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_836 (ec83087_5791_1_1381 p) (ec83087_5791_1_3193 p) (ec83087_5791_1_7829 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_836 (ec83087_5791_1_3193 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_836 (ec83087_5791_1_1381 p) (ec83087_5791_1_3193 p) (ec83087_5791_1_7829 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_410 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_612) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_612 (ec83087_5791_1_410 p) (ec83087_5791_1_2917 p) (ec83087_5791_1_7860 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_612 (ec83087_5791_1_2917 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_612 (ec83087_5791_1_410 p) (ec83087_5791_1_2917 p) (ec83087_5791_1_7860 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_410 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_612) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_612 (ec83087_5791_1_410 p) (ec83087_5791_1_2917 p) (ec83087_5791_1_7860 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1381 p) ec83087_5791_1_2812 → @Eq Real (ec83087_5791_1_1381 p) (ec83087_5791_1_605 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2858 ec83087_5791_1_2812) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5315 p m ν t (ec83087_5791_1_605 p) (ec83087_5791_1_1381 p) ec83087_5791_1_2858 ec83087_5791_1_2812 (ec83087_5791_1_7857 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1672 p) (ec83087_5791_1_1383 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2992 ec83087_5791_1_3668) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7682 p m ν t (ec83087_5791_1_5634 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2992 ec83087_5791_1_3668) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7903 p m ν t (ec83087_5791_1_3700 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_1289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_425 ec83087_5791_1_1289 (ec83087_5791_1_2338 p) (ec83087_5791_1_7887 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_425 (ec83087_5791_1_2338 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_425 ec83087_5791_1_1289 (ec83087_5791_1_2338 p) (ec83087_5791_1_7887 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_1289) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_425 ec83087_5791_1_1289 (ec83087_5791_1_2338 p) (ec83087_5791_1_7887 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5791_1_410 p))) (Nat.mul (nat_lit 300) ec83087_5791_1_2794) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5320 p m ν t (ec83087_5791_1_410 p) ec83087_5791_1_2794 (nat_lit 300) (ec83087_5791_1_7888 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_410 p)) (Nat.mul (nat_lit 2) ec83087_5791_1_2787) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5316 p m ν t (ec83087_5791_1_410 p) ec83087_5791_1_2787 (nat_lit 2) (ec83087_5791_1_7886 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3420 ec83087_5791_1_3334) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6932 p m ν t (ec83087_5791_1_7004 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3420 ec83087_5791_1_3334) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7924 p m ν t (ec83087_5791_1_1377 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4179 Bool.false (nat_lit 644245094399) (ec83087_5791_1_7904 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_235 ec83087_5791_1_1641 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_235 (ec83087_5791_1_1379 p) ec83087_5791_1_1641 (ec83087_5791_1_7911 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1379 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_235) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_235 (ec83087_5791_1_1379 p) ec83087_5791_1_1641 (ec83087_5791_1_7911 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5791_1_1289)) (Nat.mul (nat_lit 100) ec83087_5791_1_2758) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5320 p m ν t ec83087_5791_1_1289 ec83087_5791_1_2758 (nat_lit 100) (ec83087_5791_1_7912 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5791_1_1289) (Nat.mul (nat_lit 406) ec83087_5791_1_2775) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5327 p m ν t (nat_lit 406) (ec83087_5791_1_7910 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1379 p) ec83087_5791_1_2743 → @Eq Real (ec83087_5791_1_1379 p) (ec83087_5791_1_538 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2822 ec83087_5791_1_2743) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5315 p m ν t (ec83087_5791_1_538 p) (ec83087_5791_1_1379 p) ec83087_5791_1_2822 ec83087_5791_1_2743 (ec83087_5791_1_7913 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 45097156607999)) ec83087_5791_1_4206) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4206 Bool.false (nat_lit 45097156607999) (ec83087_5791_1_7925 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_112 ec83087_5791_1_807 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_112 ec83087_5791_1_1270 ec83087_5791_1_807 (ec83087_5791_1_7938 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_1270) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_112 ec83087_5791_1_1270 ec83087_5791_1_807 (ec83087_5791_1_7938 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_518 ec83087_5791_1_2707 → @LT.lt Real Real.instLT ec83087_5791_1_1359 ec83087_5791_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2784 ec83087_5791_1_2707) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5319 p m ν t ec83087_5791_1_1359 ec83087_5791_1_518 ec83087_5791_1_2784 ec83087_5791_1_2707 (ec83087_5791_1_7941 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_3865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4216 ec83087_5791_1_3865) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4216 ec83087_5791_1_3865 Bool.false Bool.false (ec83087_5791_1_7956 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2180764680584627599501775473256350867788480)) (ec83087_5791_1_7963 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_453 ec83087_5791_1_2709 → @Eq Real ec83087_5791_1_1270 ec83087_5791_1_453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2686 ec83087_5791_1_2709) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5321 p m ν t ec83087_5791_1_1270 ec83087_5791_1_453 ec83087_5791_1_2686 ec83087_5791_1_2709 (ec83087_5791_1_7965 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2035 p) (ec83087_5791_1_1721 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3684 ec83087_5791_1_2911) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5826 p m ν t (ec83087_5791_1_7766 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3684 ec83087_5791_1_2911) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7999 p m ν t (ec83087_5791_1_1883 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_5791_1_280) (Nat.mul (nat_lit 70) ec83087_5791_1_2665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5325 p m ν t (nat_lit 70) (ec83087_5791_1_7984 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5791_1_280) (Nat.mul (nat_lit 2) ec83087_5791_1_2665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5325 p m ν t (nat_lit 2) (ec83087_5791_1_7984 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4161 Bool.false (nat_lit 644245094399) (ec83087_5791_1_8001 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add (nat_lit 0) ec83087_5791_1_2665) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5319 p m ν t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_2665 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_5310 p m ν t)) (ec83087_5791_1_7984 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add (nat_lit 0) ec83087_5791_1_2665) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8032 p m ν t OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_5791_1_8038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1301 p) (ec83087_5791_1_267 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3236 ec83087_5791_1_3467) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7290 p m ν t (ec83087_5791_1_6845 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3236 ec83087_5791_1_3467) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8038 p m ν t (ec83087_5791_1_1108 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4394 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4175 ec83087_5791_1_4394) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4175 ec83087_5791_1_4394 Bool.false Bool.false (ec83087_5791_1_8026 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 545191170146156899786729007143782398229927)) ec83087_5791_1_2683) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_2683 Bool.true (nat_lit 545191170146156899786729007143782398229927) (ec83087_5791_1_8033 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4182 Bool.false (nat_lit 644245094399) (ec83087_5791_1_8039 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_3838 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2746 ec83087_5791_1_3838) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_2746 ec83087_5791_1_3838 Bool.true Bool.true (ec83087_5791_1_8048 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3318 ec83087_5791_1_3253) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7127 p m ν t (ec83087_5791_1_7206 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3318 ec83087_5791_1_3253) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8066 p m ν t (ec83087_5791_1_1375 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2103 p) (ec83087_5791_1_2054 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3541 ec83087_5791_1_2912) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6385 p m ν t (ec83087_5791_1_7764 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3541 ec83087_5791_1_2912) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8086 p m ν t (ec83087_5791_1_2046 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 29554872554618879999999)) ec83087_5791_1_4145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4145 Bool.false (nat_lit 29554872554618879999999) (ec83087_5791_1_8067 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4116) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4116 Bool.false (nat_lit 644245094399) (ec83087_5791_1_8087 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)) (Nat.add ec83087_5791_1_3376 ec83087_5791_1_3158) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6985 p m ν t (ec83087_5791_1_7420 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4201 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4127 ec83087_5791_1_4201) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4127 ec83087_5791_1_4201 Bool.false Bool.false (ec83087_5791_1_8101 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_311 ec83087_5791_1_142) (Nat.add ec83087_5791_1_3209 ec83087_5791_1_3199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7456 p m ν t (ec83087_5791_1_7298 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1383 p) (ec83087_5791_1_1320 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3225 ec83087_5791_1_3008) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7343 p m ν t (ec83087_5791_1_7656 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3225 ec83087_5791_1_3008) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8211 p m ν t (ec83087_5791_1_1313 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4038) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4038 Bool.false (nat_lit 644245094399) (ec83087_5791_1_8212 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4407 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4048 ec83087_5791_1_4407) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4048 ec83087_5791_1_4407 Bool.false Bool.false (ec83087_5791_1_8218 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real ec83087_5791_1_146 ec83087_5791_1_1289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3187 ec83087_5791_1_2775) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7412 p m ν t (ec83087_5791_1_7910 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3187 ec83087_5791_1_2775) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8296 p m ν t (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5791_1_8305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE ec83087_5791_1_266 ec83087_5791_1_1321 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3230 ec83087_5791_1_2807) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7404 p m ν t (ec83087_5791_1_7942 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3230 ec83087_5791_1_2807) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8305 p m ν t ec83087_5791_1_966

omit fit hP hm hL in
private theorem ec83087_5791_1_8308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 2576980377599)) ec83087_5791_1_3962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_3962 Bool.false (nat_lit 2576980377599) (ec83087_5791_1_8297 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 5033164799)) ec83087_5791_1_3983) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_3983 Bool.false (nat_lit 5033164799) (ec83087_5791_1_8306 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3969 ec83087_5791_1_4606) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_3969 ec83087_5791_1_4606 Bool.false Bool.false (ec83087_5791_1_8308 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3993 ec83087_5791_1_4200) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_3993 ec83087_5791_1_4200 Bool.false Bool.false (ec83087_5791_1_8313 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1382 p) (ec83087_5791_1_706 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2949 ec83087_5791_1_2813) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7762 p m ν t (ec83087_5791_1_7914 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2949 ec83087_5791_1_2813) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8367 p m ν t (ec83087_5791_1_1190 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_3919) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_3919 Bool.false (nat_lit 644245094399) (ec83087_5791_1_8368 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1381 p) (ec83087_5791_1_605 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2858 ec83087_5791_1_2812) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7890 p m ν t (ec83087_5791_1_7858 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2858 ec83087_5791_1_2812) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8385 p m ν t (ec83087_5791_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 2955487255461887999)) ec83087_5791_1_3895) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_3895 Bool.false (nat_lit 2955487255461887999) (ec83087_5791_1_8386 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4630 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3911 ec83087_5791_1_4630) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_3911 ec83087_5791_1_4630 Bool.false Bool.false (ec83087_5791_1_8393 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1379 p) (ec83087_5791_1_538 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2822 ec83087_5791_1_2743) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7945 p m ν t (ec83087_5791_1_7939 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2822 ec83087_5791_1_2743) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8410 p m ν t (ec83087_5791_1_1191 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1876 m t) (ec83087_5791_1_1727 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3025 ec83087_5791_1_4118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7657 p m ν t (ec83087_5791_1_8103 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3025 ec83087_5791_1_4118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8412 p m ν t (ec83087_5791_1_1709 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 4294967295)) ec83087_5791_1_3841) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_3841 Bool.false (nat_lit 4294967295) (ec83087_5791_1_8411 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 149)) ec83087_5791_1_4406) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4406 Bool.false (nat_lit 149) (ec83087_5791_1_8413 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT ec83087_5791_1_1359 ec83087_5791_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2784 ec83087_5791_1_2707) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7967 p m ν t (ec83087_5791_1_8010 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2784 ec83087_5791_1_2707) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8426 p m ν t OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_5791_1_8431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real ec83087_5791_1_1270 ec83087_5791_1_453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2686 ec83087_5791_1_2709) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7987 p m ν t (ec83087_5791_1_8013 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2686 ec83087_5791_1_2709) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8431 p m ν t ec83087_5791_1_1546

omit fit hP hm hL in
private theorem ec83087_5791_1_8433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 46204551167)) ec83087_5791_1_3818) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_3818 Bool.true (nat_lit 46204551167) (ec83087_5791_1_8427 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_5791_1_3792) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_3792 Bool.false (nat_lit 299) (ec83087_5791_1_8432 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4160 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3801 ec83087_5791_1_4160) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_3801 ec83087_5791_1_4160 Bool.false Bool.false (ec83087_5791_1_8437 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4127 ec83087_5791_1_4201) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8108 p m ν t (ec83087_5791_1_7926 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real ec83087_5791_1_150 ec83087_5791_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2985 ec83087_5791_1_4080) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7730 p m ν t (ec83087_5791_1_8163 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2985 ec83087_5791_1_4080) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8451 p m ν t ec83087_5791_1_941

omit fit hP hm hL in
private theorem ec83087_5791_1_8454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 1288490188799)) ec83087_5791_1_4384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4384 Bool.false (nat_lit 1288490188799) (ec83087_5791_1_8452 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4322 ec83087_5791_1_3930) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7155 p m ν t (ec83087_5791_1_8378 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4716 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4618 ec83087_5791_1_4716) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4618 ec83087_5791_1_4716 Bool.false Bool.false (ec83087_5791_1_8489 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3993 ec83087_5791_1_4200) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8329 p m ν t (ec83087_5791_1_8050 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4216 ec83087_5791_1_3865) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7978 p m ν t (ec83087_5791_1_8415 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4771 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4574 ec83087_5791_1_4771) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4574 ec83087_5791_1_4771 Bool.false Bool.false (ec83087_5791_1_8560 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_2746 ec83087_5791_1_3838) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8058 p m ν t (ec83087_5791_1_8433 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4212 ec83087_5791_1_4523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4212 ec83087_5791_1_4523 Bool.true Bool.false (ec83087_5791_1_8571 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3801 ec83087_5791_1_4160) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8443 p m ν t (ec83087_5791_1_8091 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4175 ec83087_5791_1_4394) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8047 p m ν t (ec83087_5791_1_8454 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4048 ec83087_5791_1_4407) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8234 p m ν t (ec83087_5791_1_8418 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4760 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4696 ec83087_5791_1_4760) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4696 ec83087_5791_1_4760 Bool.false Bool.false (ec83087_5791_1_8582 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3911 ec83087_5791_1_4630) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8404 p m ν t (ec83087_5791_1_8450 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3969 ec83087_5791_1_4606) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8323 p m ν t (ec83087_5791_1_8538 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4618 ec83087_5791_1_4716) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8494 p m ν t (ec83087_5791_1_8576 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4986 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4923 ec83087_5791_1_4986) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4923 ec83087_5791_1_4986 Bool.false Bool.false (ec83087_5791_1_8633 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4212 ec83087_5791_1_4523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8572 p m ν t (ec83087_5791_1_8575 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4954 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4765 ec83087_5791_1_4954) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4765 ec83087_5791_1_4954 Bool.true Bool.false (ec83087_5791_1_8640 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4574 ec83087_5791_1_4771) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8562 p m ν t (ec83087_5791_1_8597 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4696 ec83087_5791_1_4760) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8583 p m ν t (ec83087_5791_1_8608 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4765 ec83087_5791_1_4954) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8641 p m ν t (ec83087_5791_1_8644 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_5239 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_5159 ec83087_5791_1_5239) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_5159 ec83087_5791_1_5239 Bool.true Bool.false (ec83087_5791_1_8666 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4923 ec83087_5791_1_4986) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8634 p m ν t (ec83087_5791_1_8651 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_5159 ec83087_5791_1_5239) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8667 p m ν t (ec83087_5791_1_8668 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8682_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_5369 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_5348 ec83087_5791_1_5369) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5495 p m ν t (ec83087_5791_1_8681 p m ν t)

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8682_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8682_q842_oai
