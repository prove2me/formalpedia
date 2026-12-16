-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_8471_1_741_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:30:40.688122+00:00
-- url     : https://prove2.me/submissions/84115b6b-af71-4bfe-ac00-859b3b82b5d9

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_f0.hex_3e.Def_OAIQ841OZ025
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (e : Env)

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem neg_rule (x : ℝ) : -x = -ₗ x := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem liftUnit (b : Bool) (z : ℝ) (s : Bool) (n d : Nat) (h : Scale z 1 s n d) :
    L b z = K b n d := by
  unfold Scale at h
  rw [h, Lsign, mul_one, K]

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    l ⋆ₗ L b 2 ≤ d ⋆ₗ K b n 1 ∧
    d ⋆ₗ K b n 1 ≤ u ⋆ₗ L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

end Scale

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
end Natural

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}

variable [Big e]

private theorem ec23643_5585_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6071600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6071600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6071600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6071600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_239 (ec23643_5585_1_481 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6071600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6071600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_239 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) ec23643_5585_1_204 ec23643_5585_1_254 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_5585_1_204) (Nat.mul n ec23643_5585_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_488 e ec23643_5585_1_204 ec23643_5585_1_254

private theorem ec23643_5585_1_506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_233 (ec23643_5585_1_479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_233 ec23643_5585_1_22 (ec23643_5585_1_479 e) (ec23643_5585_1_484 e)

private theorem ec23643_5585_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_223 (ec23643_5585_1_476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_223 ec23643_5585_1_23 (ec23643_5585_1_476 e) (ec23643_5585_1_506 e)

private theorem ec23643_5585_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_215 (ec23643_5585_1_474 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_215 ec23643_5585_1_20 (ec23643_5585_1_474 e) (ec23643_5585_1_507 e)

private theorem ec23643_5585_1_510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_206 (ec23643_5585_1_471 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_206 (ec23643_5585_1_228 e) (ec23643_5585_1_471 e) (ec23643_5585_1_508 e)

private theorem ec23643_5585_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_195 (ec23643_5585_1_467 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_195 (ec23643_5585_1_208 e) (ec23643_5585_1_467 e) (ec23643_5585_1_510 e)

private theorem ec23643_5585_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_187 (ec23643_5585_1_462 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_187 (ec23643_5585_1_259 e) (ec23643_5585_1_462 e) (ec23643_5585_1_511 e)

private theorem ec23643_5585_1_513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_182 (ec23643_5585_1_452 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_182 (ec23643_5585_1_360 e) (ec23643_5585_1_452 e) (ec23643_5585_1_512 e)

private theorem ec23643_5585_1_514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_172 (ec23643_5585_1_437 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_172 (ec23643_5585_1_118 e) (ec23643_5585_1_437 e) (ec23643_5585_1_513 e)

private theorem ec23643_5585_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_135 (ec23643_5585_1_427 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_135 (ec23643_5585_1_72 e) (ec23643_5585_1_427 e) (ec23643_5585_1_514 e)

private theorem ec23643_5585_1_517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_104 ec23643_5585_1_390 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_104 (ec23643_5585_1_220 e) ec23643_5585_1_390 (ec23643_5585_1_515 e)

private theorem ec23643_5585_1_518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_67 ec23643_5585_1_357 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_67 ec23643_5585_1_197 ec23643_5585_1_357 (ec23643_5585_1_517 e)

private theorem ec23643_5585_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_32 ec23643_5585_1_272 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_32 ec23643_5585_1_209 ec23643_5585_1_272 (ec23643_5585_1_518 e)

private theorem ec23643_5585_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) ec23643_5585_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 ec23643_5585_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_482 e ec23643_5585_1_19 ec23643_5585_1_204 ec23643_5585_1_127 (ec23643_5585_1_521 e)

private theorem ec23643_5585_1_537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_5585_1_204) (Nat.mul (nat_lit 406) ec23643_5585_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_499 e (nat_lit 406) (ec23643_5585_1_528 e)

private theorem ec23643_5585_1_546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_5585_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_5585_1_204) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_339 ec23643_5585_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_490 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_5585_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_5585_1_204) ec23643_5585_1_339 ec23643_5585_1_264 (ec23643_5585_1_492 e ec23643_5585_1_22 ec23643_5585_1_335 (nat_lit 256) (ec23643_5585_1_487 e ec23643_5585_1_233 ec23643_5585_1_22 (ec23643_5585_1_479 e) (ec23643_5585_1_484 e))) (ec23643_5585_1_537 e)

private theorem ec23643_5585_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_339 ec23643_5585_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_546 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec23643_7481_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_213 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_7481_1_213 e))) (ec23643_7481_1_213 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_7481_1_213 e)

private theorem ec23643_7481_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_213 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_220 e).1

private theorem ec23643_7481_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_235 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_7481_1_235 e))) (ec23643_7481_1_235 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_7481_1_235 e)

private theorem ec23643_7481_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_219 e) ec23643_7481_1_197) (ec23643_7481_1_219 e) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_7481_1_219 e) ec23643_7481_1_197 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec23643_7481_1_171 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 4)))

private theorem ec23643_7481_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LT.lt Real Real.instLT (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LE.le Real Real.instLE (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LE.le Real Real.instLE (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LE.le Real Real.instLE (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_239 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_239 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)

private theorem ec23643_7481_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) ec23643_7481_1_27 (ec23643_7481_1_400 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)

private theorem ec23643_7481_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)

private theorem ec23643_7481_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)

private theorem ec23643_7481_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_398 e) ec23643_7481_1_198) (ec23643_7481_1_398 e) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_7481_1_398 e) ec23643_7481_1_198 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec23643_7481_1_179 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2)))

private theorem ec23643_7481_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) ec23643_7481_1_12 (ec23643_7481_1_256 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) ec23643_7481_1_12 (ec23643_7481_1_320 e) (ec23643_7481_1_256 e) (ec23643_7481_1_418 e)

private theorem ec23643_7481_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_306 (ec23643_7481_1_621 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_384 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) (Nat.add ec23643_7481_1_85 ec23643_7481_1_170) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_320 e) (nat_lit 0) (ec23643_7481_1_45 ec23643_7481_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_7481_1_417 e)) (ec23643_7481_1_421 e ec23643_7481_1_12 (ec23643_7481_1_320 e) (ec23643_7481_1_256 e) (ec23643_7481_1_418 e)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_417 e) ec23643_7481_1_85 ec23643_7481_1_170 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_7481_1_417 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_219 e) (nat_lit 0) ec23643_7481_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_7481_1_417 e)) (ec23643_7481_1_420 e (nat_lit 1) (ec23643_7481_1_219 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec23643_7481_1_563 e)) (ec23643_7481_1_222 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_417 e) (ec23643_7481_1_219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_320 e)) ec23643_7481_1_51 ec23643_7481_1_102 (ec23643_7481_1_421 e (nat_lit 1) (ec23643_7481_1_219 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec23643_7481_1_563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_7481_1_417 e) (ec23643_7481_1_320 e) ec23643_7481_1_86 (nat_lit 4) (ec23643_7481_1_420 e ec23643_7481_1_12 (ec23643_7481_1_320 e) (ec23643_7481_1_256 e) (ec23643_7481_1_418 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec23643_7481_1_320 e) (ec23643_7481_1_219 e) Bool.false (nat_lit 1) (nat_lit 3) (ec23643_7481_1_374 e))))) (ec23643_7481_1_245 e).1

private theorem ec23643_7481_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_298 (ec23643_7481_1_620 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_298 ec23643_7481_1_21 (ec23643_7481_1_620 e) (ec23643_7481_1_622 e)

private theorem ec23643_7481_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_290 (ec23643_7481_1_619 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_290 (ec23643_7481_1_213 e) (ec23643_7481_1_619 e) (ec23643_7481_1_649 e)

private theorem ec23643_7481_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_286 (ec23643_7481_1_618 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_286 ec23643_7481_1_22 (ec23643_7481_1_618 e) (ec23643_7481_1_653 e)

private theorem ec23643_7481_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_279 (ec23643_7481_1_615 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_279 (ec23643_7481_1_236 e) (ec23643_7481_1_615 e) (ec23643_7481_1_660 e)

private theorem ec23643_7481_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_275 (ec23643_7481_1_614 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_275 (ec23643_7481_1_235 e) (ec23643_7481_1_614 e) (ec23643_7481_1_666 e)

private theorem ec23643_7481_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_273 (ec23643_7481_1_613 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_273 (ec23643_7481_1_208 e) (ec23643_7481_1_613 e) (ec23643_7481_1_671 e)

private theorem ec23643_7481_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_271 (ec23643_7481_1_612 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_271 ec23643_7481_1_23 (ec23643_7481_1_612 e) (ec23643_7481_1_679 e)

private theorem ec23643_7481_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_266 (ec23643_7481_1_607 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_266 (ec23643_7481_1_255 e) (ec23643_7481_1_607 e) (ec23643_7481_1_684 e)

private theorem ec23643_7481_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_262 (ec23643_7481_1_606 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_262 (ec23643_7481_1_326 e) (ec23643_7481_1_606 e) (ec23643_7481_1_697 e)

private theorem ec23643_7481_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_260 (ec23643_7481_1_605 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_260 (ec23643_7481_1_231 e) (ec23643_7481_1_605 e) (ec23643_7481_1_702 e)

private theorem ec23643_7481_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_254 (ec23643_7481_1_604 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_254 (ec23643_7481_1_206 e) (ec23643_7481_1_604 e) (ec23643_7481_1_711 e)

private theorem ec23643_7481_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_243 (ec23643_7481_1_602 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_243 (ec23643_7481_1_299 e) (ec23643_7481_1_602 e) (ec23643_7481_1_720 e)

private theorem ec23643_7481_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_226 (ec23643_7481_1_599 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_226 (ec23643_7481_1_278 e) (ec23643_7481_1_599 e) (ec23643_7481_1_728 e)

private theorem ec23643_7481_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_211 ec23643_7481_1_24 (ec23643_7481_1_598 e) (ec23643_7481_1_732 e)

private theorem ec23643_7481_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_211 (ec23643_7481_1_598 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_211 ec23643_7481_1_24 (ec23643_7481_1_598 e) (ec23643_7481_1_732 e)

private theorem ec23643_7481_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_193 (ec23643_7481_1_596 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_193 (ec23643_7481_1_402 e) (ec23643_7481_1_596 e) (ec23643_7481_1_741 e)

private theorem ec23643_7481_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_402 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_193 (ec23643_7481_1_402 e) (ec23643_7481_1_596 e) (ec23643_7481_1_741 e)

private theorem ec23643_7481_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_24) ec23643_7481_1_375 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24)) (Nat.add ec23643_7481_1_371 ec23643_7481_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_636 e (ec23643_7481_1_402 e) ec23643_7481_1_24 ec23643_7481_1_371 ec23643_7481_1_375 (ec23643_7481_1_744 e)

private theorem ec23643_7481_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_180 (ec23643_7481_1_595 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_180 (ec23643_7481_1_237 e) (ec23643_7481_1_595 e) (ec23643_7481_1_743 e)

private theorem ec23643_7481_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_159 (ec23643_7481_1_592 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_159 (ec23643_7481_1_351 e) (ec23643_7481_1_592 e) (ec23643_7481_1_752 e)

private theorem ec23643_7481_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_137 (ec23643_7481_1_584 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_137 (ec23643_7481_1_344 e) (ec23643_7481_1_584 e) (ec23643_7481_1_755 e)

private theorem ec23643_7481_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_129 (ec23643_7481_1_578 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_129 (ec23643_7481_1_460 e) (ec23643_7481_1_578 e) (ec23643_7481_1_764 e)

private theorem ec23643_7481_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_112 (ec23643_7481_1_572 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_112 (ec23643_7481_1_348 e) (ec23643_7481_1_572 e) (ec23643_7481_1_771 e)

private theorem ec23643_7481_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_82 (ec23643_7481_1_450 e) (ec23643_7481_1_557 e) (ec23643_7481_1_775 e)

private theorem ec23643_7481_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24)) (Nat.add ec23643_7481_1_371 ec23643_7481_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_749 e (ec23643_7481_1_739 e)

private theorem ec23643_7481_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_450 e) ec23643_7481_1_346 → @Eq Real (ec23643_7481_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_482 ec23643_7481_1_346) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24) (ec23643_7481_1_450 e) ec23643_7481_1_482 ec23643_7481_1_346 (ec23643_7481_1_831 e)

private theorem ec23643_7481_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_482 ec23643_7481_1_346) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_835 e (ec23643_7481_1_781 e)

private theorem ec23643_7481_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_482 ec23643_7481_1_346) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_867 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_7481_1_448 e) (ec23643_7481_1_398 e) Bool.false (nat_lit 1) (nat_lit 2) (ec23643_7481_1_468 e) ((by decide +kernel))).1 (ec23643_7481_1_647 e))

private theorem ec23643_8471_1_15 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec23643_8471_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (ec23643_8471_1_55 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec23643_8471_1_55 e)

private theorem ec23643_8471_1_103 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_105 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_110 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_112 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec23643_8471_1_78 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec23643_8471_1_78 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec23643_8471_1_78

private theorem ec23643_8471_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s ec23643_8471_1_60 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_124 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_135 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 108) ec23643_8471_1_72 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 s ec23643_8471_1_72 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 108) ec23643_8471_1_72

private theorem ec23643_8471_1_144 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 15924) ec23643_8471_1_60 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 15924) ec23643_8471_1_60

private theorem ec23643_8471_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_8471_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (ec23643_8471_1_55 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_90 e ec23643_8471_1_25 ((by decide +kernel))

private theorem ec23643_8471_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_8471_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_55 e) → @LE.le Real Real.instLE (ec23643_8471_1_55 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_255 e).2

private theorem ec23643_8471_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_8471_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_90 e ec23643_8471_1_26 ((by decide +kernel))).2.2.1

private theorem ec23643_8471_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_8471_1_55 e) ec23643_8471_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_8471_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_258 e).2.1

private theorem ec23643_8471_1_286 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_8471_1_283)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_8471_1_283)) ec23643_8471_1_283) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec23643_8471_1_283

private theorem ec23643_8471_1_287 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_8471_1_283)) ec23643_8471_1_283 :=
  ec23643_8471_1_286.2

private theorem ec23643_8471_1_288 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_8471_1_283) :=
  ec23643_8471_1_286.1

private theorem ec23643_8471_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_8471_1_306 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_8471_1_306 e))) (ec23643_8471_1_306 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_8471_1_306 e)

private theorem ec23643_8471_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_8471_1_306 e))) (ec23643_8471_1_306 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_314 e).2

private theorem ec23643_8471_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_8471_1_336 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_8471_1_336 e))) (ec23643_8471_1_336 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_8471_1_336 e)

private theorem ec23643_8471_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_8471_1_336 e))) (ec23643_8471_1_336 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_341 e).2

private theorem ec23643_8471_1_376 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23643_8471_1_283) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec23643_8471_1_49)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec23643_8471_1_283 ec23643_8471_1_49 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec23643_8471_1_410 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 ec23643_8471_1_72 ec23643_8471_1_378 :=
  ec23643_8471_1_136 ec23643_8471_1_378

private theorem ec23643_8471_1_412 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_72 d) :=
  ec23643_8471_1_121 ec23643_8471_1_378

private theorem ec23643_8471_1_413 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_72 d) :=
  ec23643_8471_1_110 ec23643_8471_1_378

private theorem ec23643_8471_1_414 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 d t :=
  ec23643_8471_1_105 ec23643_8471_1_378

private theorem ec23643_8471_1_419 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_8471_1_411

private theorem ec23643_8471_1_423 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402

private theorem ec23643_8471_1_424 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 ec23643_8471_1_38 ec23643_8471_1_402 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402

private theorem ec23643_8471_1_426 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402

private theorem ec23643_8471_1_428 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_8471_1_425

private theorem ec23643_8471_1_429 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_425 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_8471_1_425

private theorem ec23643_8471_1_437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) ec23643_8471_1_43 (ec23643_8471_1_420 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)

private theorem ec23643_8471_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294582732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294582732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294582732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_43 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)

private theorem ec23643_8471_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294582732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294582732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294582732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_43 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e)

private theorem ec23643_8471_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_441 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_441 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_441 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_441 e)

private theorem ec23643_8471_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_441 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_441 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_441 e)

private theorem ec23643_8471_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_284) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_55 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec23643_8471_1_284 (ec23643_8471_1_55 e) (ec23643_8471_1_15 e ec_h0) ec23643_8471_1_288

private theorem ec23643_8471_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LT.lt Real Real.instLT (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LE.le Real Real.instLE (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_317 e) → @LE.le Real Real.instLE (ec23643_8471_1_317 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_8471_1_346 e) → @LE.le Real Real.instLE (ec23643_8471_1_346 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_317 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_346 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_317 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_346 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)

private theorem ec23643_8471_1_462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435

private theorem ec23643_8471_1_463 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 ec23643_8471_1_72 ec23643_8471_1_433 :=
  ec23643_8471_1_136 ec23643_8471_1_433

private theorem ec23643_8471_1_464 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 ec23643_8471_1_60 ec23643_8471_1_434 :=
  ec23643_8471_1_113 ec23643_8471_1_434

private theorem ec23643_8471_1_467 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_72 d) :=
  ec23643_8471_1_110 ec23643_8471_1_433

private theorem ec23643_8471_1_468 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435

private theorem ec23643_8471_1_469 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 ec23643_8471_1_71 ec23643_8471_1_435 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435

private theorem ec23643_8471_1_470 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 d t :=
  ec23643_8471_1_103 ec23643_8471_1_434

private theorem ec23643_8471_1_471 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435

private theorem ec23643_8471_1_472 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_60 d) :=
  ec23643_8471_1_124 ec23643_8471_1_434

private theorem ec23643_8471_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_72 d) :=
  ec23643_8471_1_121 ec23643_8471_1_433

private theorem ec23643_8471_1_476 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 d t :=
  ec23643_8471_1_105 ec23643_8471_1_433

private theorem ec23643_8471_1_477 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_60 d) :=
  ec23643_8471_1_134 ec23643_8471_1_434

private theorem ec23643_8471_1_479 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_8471_1_466

private theorem ec23643_8471_1_480 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_8471_1_475 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_8471_1_475 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec23643_8471_1_475

private theorem ec23643_8471_1_481 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_466 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_8471_1_466

private theorem ec23643_8471_1_482 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_475 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_8471_1_475

private theorem ec23643_8471_1_484 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_465 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_465 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_8471_1_465

private theorem ec23643_8471_1_485 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_8471_1_475

private theorem ec23643_8471_1_486 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_465 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_8471_1_465 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_8471_1_465

private theorem ec23643_8471_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)

private theorem ec23643_8471_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)

private theorem ec23643_8471_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_66 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)

private theorem ec23643_8471_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_66 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)

private theorem ec23643_8471_1_501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) ec23643_8471_1_67 (ec23643_8471_1_457 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)

private theorem ec23643_8471_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)

private theorem ec23643_8471_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) ec23643_8471_1_66 (ec23643_8471_1_459 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e)

private theorem ec23643_8471_1_505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e)

private theorem ec23643_8471_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_498 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_498 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_498 e)

private theorem ec23643_8471_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_497 e)

private theorem ec23643_8471_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_64 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)

private theorem ec23643_8471_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)

private theorem ec23643_8471_1_524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) ec23643_8471_1_64 (ec23643_8471_1_514 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)

private theorem ec23643_8471_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_64 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)

private theorem ec23643_8471_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_523 e)

private theorem ec23643_8471_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294587852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294587852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)

private theorem ec23643_8471_1_533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) ec23643_8471_1_73 (ec23643_8471_1_520 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)

private theorem ec23643_8471_1_534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294587852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294587852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_73 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)

private theorem ec23643_8471_1_536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294587852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294587852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_73 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e)

private theorem ec23643_8471_1_538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_535 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_535 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_535 e)

private theorem ec23643_8471_1_539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_535 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_535 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_535 e)

private theorem ec23643_8471_1_545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_523 e) ec23643_8471_1_49 ec23643_8471_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_8471_1_49) (Nat.mul n ec23643_8471_1_158) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_523 e) ec23643_8471_1_49 ec23643_8471_1_158

private theorem ec23643_8471_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)

private theorem ec23643_8471_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_114 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)

private theorem ec23643_8471_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) ec23643_8471_1_114 (ec23643_8471_1_542 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)

private theorem ec23643_8471_1_550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_114 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)

private theorem ec23643_8471_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_551 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_551 e)

private theorem ec23643_8471_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_452 e).1 (ec23643_8471_1_314 e).1 (ec23643_8471_1_341 e).1

private theorem ec23643_8471_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 ec23643_8471_1_33 ec23643_8471_1_285 :=
  ec23643_8471_1_414 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_285 ec23643_8471_1_410

private theorem ec23643_8471_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_478 e) ec23643_8471_1_295) (ec23643_8471_1_478 e) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_8471_1_478 e) ec23643_8471_1_295 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec23643_8471_1_275 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2)))

private theorem ec23643_8471_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 ec23643_8471_1_20 ec23643_8471_1_157 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 ec23643_8471_1_20 ec23643_8471_1_293 ec23643_8471_1_157 ec23643_8471_1_424

private theorem ec23643_8471_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) ec23643_8471_1_21 ec23643_8471_1_160 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) ec23643_8471_1_21 (ec23643_8471_1_336 e) ec23643_8471_1_160 (ec23643_8471_1_437 e)

private theorem ec23643_8471_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_60 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_134 (ec23643_8471_1_575 e)

private theorem ec23643_8471_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_60 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_124 (ec23643_8471_1_575 e)

private theorem ec23643_8471_1_580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_103 (ec23643_8471_1_575 e)

private theorem ec23643_8471_1_581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) ec23643_8471_1_60 (ec23643_8471_1_575 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_113 (ec23643_8471_1_575 e)

private theorem ec23643_8471_1_583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_582 e)

private theorem ec23643_8471_1_584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_582 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_582 e)

private theorem ec23643_8471_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_582 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_582 e)

private theorem ec23643_8471_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) ec23643_8471_1_126 (ec23643_8471_1_586 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)

private theorem ec23643_8471_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294602240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294602240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_126 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)

private theorem ec23643_8471_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294602240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294602240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)

private theorem ec23643_8471_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294602240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294602240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_126 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)

private theorem ec23643_8471_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_592 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_592 e)

private theorem ec23643_8471_1_599 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 ec23643_8471_1_33 ec23643_8471_1_401 :=
  ec23643_8471_1_476 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_401 ec23643_8471_1_463

private theorem ec23643_8471_1_600 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 ec23643_8471_1_37 ec23643_8471_1_403 :=
  ec23643_8471_1_462 ec23643_8471_1_37 ec23643_8471_1_22 ec23643_8471_1_403 ec23643_8471_1_469

private theorem ec23643_8471_1_601 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 ec23643_8471_1_34 ec23643_8471_1_399 :=
  ec23643_8471_1_470 ec23643_8471_1_34 ec23643_8471_1_22 ec23643_8471_1_399 ec23643_8471_1_464

private theorem ec23643_8471_1_603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) ec23643_8471_1_35 (ec23643_8471_1_587 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)

private theorem ec23643_8471_1_605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)

private theorem ec23643_8471_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e)

private theorem ec23643_8471_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_8471_1_317 e) (ec23643_8471_1_346 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_317 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_8471_1_346 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_8471_1_452 e).2.2.2.2.2.2.2.2.2.2.1 (ec23643_8471_1_564 e)

private theorem ec23643_8471_1_608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_378 ec23643_8471_1_16 ec23643_8471_1_190 :=
  ec23643_8471_1_414 ec23643_8471_1_16 ec23643_8471_1_23 ec23643_8471_1_190 ec23643_8471_1_565

private theorem ec23643_8471_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) ec23643_8471_1_49 ec23643_8471_1_193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_8471_1_49) (Nat.mul n ec23643_8471_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_596 e ec23643_8471_1_49 ec23643_8471_1_193

private theorem ec23643_8471_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) ec23643_8471_1_29 (ec23643_8471_1_416 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_495 e ec23643_8471_1_29 (ec23643_8471_1_96 e) (ec23643_8471_1_416 e) (ec23643_8471_1_503 e)

private theorem ec23643_8471_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) ec23643_8471_1_31 (ec23643_8471_1_315 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_496 e ec23643_8471_1_31 (ec23643_8471_1_328 e) (ec23643_8471_1_315 e) (ec23643_8471_1_501 e)

private theorem ec23643_8471_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) ec23643_8471_1_107 (ec23643_8471_1_613 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)

private theorem ec23643_8471_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 246280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 246280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_107 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)

private theorem ec23643_8471_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 246280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 246280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_107 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)

private theorem ec23643_8471_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 246280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 246280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)

private theorem ec23643_8471_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_616 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_616 e)

private theorem ec23643_8471_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)

private theorem ec23643_8471_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_248 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)

private theorem ec23643_8471_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_248 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)

private theorem ec23643_8471_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_248 (ec23643_8471_1_614 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)

private theorem ec23643_8471_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_627 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_627 e)

private theorem ec23643_8471_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) ec23643_8471_1_49 ec23643_8471_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_8471_1_49) (Nat.mul n ec23643_8471_1_177) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_623 e ec23643_8471_1_49 ec23643_8471_1_177

private theorem ec23643_8471_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) ec23643_8471_1_30 (ec23643_8471_1_408 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_522 e ec23643_8471_1_30 (ec23643_8471_1_329 e) (ec23643_8471_1_408 e) (ec23643_8471_1_524 e)

private theorem ec23643_8471_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) ec23643_8471_1_40 (ec23643_8471_1_421 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_532 e ec23643_8471_1_40 (ec23643_8471_1_368 e) (ec23643_8471_1_421 e) (ec23643_8471_1_533 e)

private theorem ec23643_8471_1_644 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 ec23643_8471_1_434 ec23643_8471_1_11 ec23643_8471_1_169 :=
  ec23643_8471_1_470 ec23643_8471_1_11 ec23643_8471_1_292 ec23643_8471_1_169 ec23643_8471_1_601

private theorem ec23643_8471_1_645 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 ec23643_8471_1_17 ec23643_8471_1_192 :=
  ec23643_8471_1_462 ec23643_8471_1_17 ec23643_8471_1_293 ec23643_8471_1_192 ec23643_8471_1_600

private theorem ec23643_8471_1_646 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_8471_1_72 ec23643_8471_1_433 ec23643_8471_1_16 ec23643_8471_1_190 :=
  ec23643_8471_1_476 ec23643_8471_1_16 ec23643_8471_1_293 ec23643_8471_1_190 ec23643_8471_1_599

private theorem ec23643_8471_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec23643_8471_1_537 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec23643_8471_1_478 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec23643_8471_1_537 e) (ec23643_8471_1_478 e) Bool.false (nat_lit 1) (nat_lit 1) (ec23643_8471_1_567 e)

private theorem ec23643_8471_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec23643_8471_1_78 (ec23643_8471_1_96 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_8471_1_112 ec23643_8471_1_299 (ec23643_8471_1_96 e) (ec23643_8471_1_112 ec23643_8471_1_283 ec23643_8471_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_8471_1_283 ec23643_8471_1_78 ec23643_8471_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_8471_1_299 ec23643_8471_1_283 ec23643_8471_1_287)) (ec23643_8471_1_449 e ec_h0)

private theorem ec23643_8471_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) ec23643_8471_1_9 ec23643_8471_1_159 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_496 e ec23643_8471_1_9 (ec23643_8471_1_96 e) ec23643_8471_1_159 (ec23643_8471_1_612 e)

private theorem ec23643_8471_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) ec23643_8471_1_62 ec23643_8471_1_450 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_547 e ec23643_8471_1_62 (ec23643_8471_1_364 e) ec23643_8471_1_450 (ec23643_8471_1_549 e)

private theorem ec23643_8471_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) ec23643_8471_1_12 ec23643_8471_1_166 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_495 e ec23643_8471_1_12 (ec23643_8471_1_329 e) ec23643_8471_1_166 (ec23643_8471_1_611 e)

private theorem ec23643_8471_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) ec23643_8471_1_7 (ec23643_8471_1_356 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_522 e ec23643_8471_1_7 ec23643_8471_1_49 (ec23643_8471_1_356 e) (ec23643_8471_1_640 e)

private theorem ec23643_8471_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_64 ec23643_8471_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_521 e ec23643_8471_1_7 ec23643_8471_1_49 (ec23643_8471_1_356 e) (ec23643_8471_1_640 e)

private theorem ec23643_8471_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) ec23643_8471_1_19 ec23643_8471_1_185 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_532 e ec23643_8471_1_19 (ec23643_8471_1_336 e) ec23643_8471_1_185 (ec23643_8471_1_643 e)

private theorem ec23643_8471_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) ec23643_8471_1_34 (ec23643_8471_1_563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_580 e ec23643_8471_1_34 ec23643_8471_1_292 (ec23643_8471_1_563 e) (ec23643_8471_1_581 e)

private theorem ec23643_8471_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) ec23643_8471_1_27 ec23643_8471_1_316 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_547 e ec23643_8471_1_27 ec23643_8471_1_293 ec23643_8471_1_316 (ec23643_8471_1_651 e)

private theorem ec23643_8471_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) ec23643_8471_1_61 (ec23643_8471_1_566 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_591 e ec23643_8471_1_61 (ec23643_8471_1_368 e) (ec23643_8471_1_566 e) (ec23643_8471_1_589 e)

private theorem ec23643_8471_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) ec23643_8471_1_18 (ec23643_8471_1_544 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) ec23643_8471_1_18 (ec23643_8471_1_478 e) (ec23643_8471_1_544 e) (ec23643_8471_1_603 e)

private theorem ec23643_8471_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_289 (ec23643_8471_1_665 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)

private theorem ec23643_8471_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_289 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)

private theorem ec23643_8471_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921876) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)

private theorem ec23643_8471_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_289 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)

private theorem ec23643_8471_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_668 e)

private theorem ec23643_8471_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) ec23643_8471_1_49 ec23643_8471_1_327 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_8471_1_49) (Nat.mul n ec23643_8471_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_674 e ec23643_8471_1_49 ec23643_8471_1_327

private theorem ec23643_8471_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) ec23643_8471_1_3 ec23643_8471_1_173 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_547 e ec23643_8471_1_3 ec23643_8471_1_99 ec23643_8471_1_173 (ec23643_8471_1_662 e)

private theorem ec23643_8471_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) ec23643_8471_1_68 (ec23643_8471_1_568 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_619 e ec23643_8471_1_68 (ec23643_8471_1_487 e) (ec23643_8471_1_568 e) (ec23643_8471_1_615 e)

private theorem ec23643_8471_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_231 (ec23643_8471_1_588 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_231 ec23643_8471_1_283 (ec23643_8471_1_588 e) (ec23643_8471_1_631 e)

private theorem ec23643_8471_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15924) ec23643_8471_1_60 (ec23643_8471_1_575 e) ec23643_8471_1_11 ec23643_8471_1_169 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_580 e ec23643_8471_1_11 (ec23643_8471_1_541 e) ec23643_8471_1_169 (ec23643_8471_1_659 e)

private theorem ec23643_8471_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_114 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_550 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec23643_8471_1_678 e)

private theorem ec23643_8471_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) ec23643_8471_1_41 (ec23643_8471_1_518 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_591 e ec23643_8471_1_41 (ec23643_8471_1_335 e) (ec23643_8471_1_518 e) (ec23643_8471_1_663 e)

private theorem ec23643_8471_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) ec23643_8471_1_32 (ec23643_8471_1_562 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_619 e ec23643_8471_1_32 ec23643_8471_1_23 (ec23643_8471_1_562 e) (ec23643_8471_1_679 e)

private theorem ec23643_8471_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) ec23643_8471_1_8 ec23643_8471_1_155 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_591 e ec23643_8471_1_8 (ec23643_8471_1_487 e) ec23643_8471_1_155 (ec23643_8471_1_683 e)

private theorem ec23643_8471_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_170 (ec23643_8471_1_570 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_170 ec23643_8471_1_299 (ec23643_8471_1_570 e) (ec23643_8471_1_680 e)

private theorem ec23643_8471_1_687 :
    @LT.lt Real Real.instLT ec23643_8471_1_302 ec23643_8471_1_83 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402 (Nat.add ec23643_8471_1_162 ec23643_8471_1_120) ec23643_8471_1_302 ec23643_8471_1_83 (Nat.mul (nat_lit 10) ec23643_8471_1_141) (Nat.mul (nat_lit 7) ec23643_8471_1_69) (ec23643_8471_1_429 ec23643_8471_1_293 ec23643_8471_1_141 (nat_lit 10) (ec23643_8471_1_426 ec23643_8471_1_20 ec23643_8471_1_293 ec23643_8471_1_157 ec23643_8471_1_424)) (ec23643_8471_1_428 ec23643_8471_1_49 ec23643_8471_1_69 (nat_lit 7) (ec23643_8471_1_423 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_8471_1_572)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_8471_1_425 ec23643_8471_1_305 ec23643_8471_1_93 ec23643_8471_1_162 ec23643_8471_1_120 (ec23643_8471_1_428 ec23643_8471_1_293 ec23643_8471_1_108 (nat_lit 100) (ec23643_8471_1_423 ec23643_8471_1_20 ec23643_8471_1_293 ec23643_8471_1_157 ec23643_8471_1_424)) (ec23643_8471_1_429 ec23643_8471_1_49 ec23643_8471_1_70 (nat_lit 70) (ec23643_8471_1_426 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_8471_1_572)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec23643_8471_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_126 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_593 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294602240)) (ec23643_8471_1_685 e)

private theorem ec23643_8471_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) ec23643_8471_1_5 ec23643_8471_1_172 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_619 e ec23643_8471_1_5 (ec23643_8471_1_541 e) ec23643_8471_1_172 (ec23643_8471_1_684 e)

private theorem ec23643_8471_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_119 (ec23643_8471_1_531 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_119 (ec23643_8471_1_328 e) (ec23643_8471_1_531 e) (ec23643_8471_1_686 e)

private theorem ec23643_8471_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_107 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_617 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 246280)) (ec23643_8471_1_689 e)

private theorem ec23643_8471_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_280 (ec23643_8471_1_661 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_280 (ec23643_8471_1_368 e) (ec23643_8471_1_661 e) (ec23643_8471_1_666 e)

private theorem ec23643_8471_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)) (ec23643_8471_1_96 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_248 ec23643_8471_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_629 e ec23643_8471_1_58 (ec23643_8471_1_96 e) (ec23643_8471_1_512 e) (ec23643_8471_1_690 e)

private theorem ec23643_8471_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_58 (ec23643_8471_1_512 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_58 (ec23643_8471_1_96 e) (ec23643_8471_1_512 e) (ec23643_8471_1_690 e)

private theorem ec23643_8471_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_39 (ec23643_8471_1_415 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_39 ec23643_8471_1_293 (ec23643_8471_1_415 e) (ec23643_8471_1_694 e)

private theorem ec23643_8471_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) ec23643_8471_1_2 ec23643_8471_1_161 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_628 e ec23643_8471_1_2 (ec23643_8471_1_329 e) ec23643_8471_1_161 (ec23643_8471_1_695 e)

private theorem ec23643_8471_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_248 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_629 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43200)) (ec23643_8471_1_696 e)

private theorem ec23643_8471_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_263 (ec23643_8471_1_658 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_263 (ec23643_8471_1_335 e) (ec23643_8471_1_658 e) (ec23643_8471_1_692 e)

private theorem ec23643_8471_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_245 (ec23643_8471_1_654 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_245 (ec23643_8471_1_487 e) (ec23643_8471_1_654 e) (ec23643_8471_1_698 e)

private theorem ec23643_8471_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_209 (ec23643_8471_1_642 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_209 (ec23643_8471_1_478 e) (ec23643_8471_1_642 e) (ec23643_8471_1_699 e)

private theorem ec23643_8471_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_156 (ec23643_8471_1_626 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_156 ec23643_8471_1_276 (ec23643_8471_1_626 e) (ec23643_8471_1_700 e)

private theorem ec23643_8471_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_132 (ec23643_8471_1_561 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_132 (ec23643_8471_1_537 e) (ec23643_8471_1_561 e) (ec23643_8471_1_701 e)

private theorem ec23643_8471_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_56 (ec23643_8471_1_517 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_56 (ec23643_8471_1_300 e) (ec23643_8471_1_517 e) (ec23643_8471_1_702 e)

private theorem ec23643_8471_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_8471_1_336 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_289 ec23643_8471_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_670 e ec23643_8471_1_28 (ec23643_8471_1_336 e) (ec23643_8471_1_407 e) (ec23643_8471_1_703 e)

private theorem ec23643_8471_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_28 (ec23643_8471_1_407 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_28 (ec23643_8471_1_336 e) (ec23643_8471_1_407 e) (ec23643_8471_1_703 e)

private theorem ec23643_8471_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) ec23643_8471_1_0 (ec23643_8471_1_360 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_669 e ec23643_8471_1_0 ec23643_8471_1_49 (ec23643_8471_1_360 e) (ec23643_8471_1_705 e)

private theorem ec23643_8471_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_289 ec23643_8471_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_667 e ec23643_8471_1_0 ec23643_8471_1_49 (ec23643_8471_1_360 e) (ec23643_8471_1_705 e)

private theorem ec23643_8471_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_516 ec23643_8471_1_488) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_516 ec23643_8471_1_488 Bool.false Bool.false (ec23643_8471_1_676 e ec23643_8471_1_513 Bool.false (nat_lit 65535) (ec23643_8471_1_672 e (ec23643_8471_1_336 e) (ec23643_8471_1_368 e) ec23643_8471_1_338 ec23643_8471_1_417 (ec23643_8471_1_704 e) (ec23643_8471_1_667 e ec23643_8471_1_280 (ec23643_8471_1_368 e) (ec23643_8471_1_661 e) (ec23643_8471_1_666 e)) (ec23643_8471_1_354 e)))

private theorem ec23643_8471_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_604 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_571 ec23643_8471_1_604) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_571 ec23643_8471_1_604 Bool.false Bool.true (ec23643_8471_1_676 e ec23643_8471_1_569 Bool.false (nat_lit 65535) (ec23643_8471_1_672 e (ec23643_8471_1_460 e) (ec23643_8471_1_487 e) ec23643_8471_1_527 ec23643_8471_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec23643_8471_1_668 e) (ec23643_8471_1_335 e) (ec23643_8471_1_368 e) ec23643_8471_1_404 ec23643_8471_1_418 (ec23643_8471_1_670 e ec23643_8471_1_263 (ec23643_8471_1_335 e) (ec23643_8471_1_658 e) (ec23643_8471_1_692 e)) (ec23643_8471_1_670 e ec23643_8471_1_280 (ec23643_8471_1_368 e) (ec23643_8471_1_661 e) (ec23643_8471_1_666 e))) (ec23643_8471_1_667 e ec23643_8471_1_245 (ec23643_8471_1_487 e) (ec23643_8471_1_654 e) (ec23643_8471_1_698 e)) (ec23643_8471_1_607 e)))

private theorem ec23643_8471_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_8471_1_335 e) (ec23643_8471_1_306 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_310 ec23643_8471_1_406) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_672 e (ec23643_8471_1_306 e) (ec23643_8471_1_335 e) ec23643_8471_1_310 ec23643_8471_1_406 (ec23643_8471_1_670 e (nat_lit 1) (ec23643_8471_1_306 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700921876)) (ec23643_8471_1_706 e)) (ec23643_8471_1_667 e ec23643_8471_1_263 (ec23643_8471_1_335 e) (ec23643_8471_1_658 e) (ec23643_8471_1_692 e))

private theorem ec23643_8471_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_310 ec23643_8471_1_406) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_710 e (ec23643_8471_1_318 e)

private theorem ec23643_8471_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_8471_1_540 e) (ec23643_8471_1_478 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_396 ec23643_8471_1_390) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_672 e (ec23643_8471_1_478 e) (ec23643_8471_1_540 e) ec23643_8471_1_396 ec23643_8471_1_390 (ec23643_8471_1_670 e ec23643_8471_1_209 (ec23643_8471_1_478 e) (ec23643_8471_1_642 e) (ec23643_8471_1_699 e)) (ec23643_8471_1_674 e (ec23643_8471_1_537 e) ec23643_8471_1_377 (nat_lit 2) (ec23643_8471_1_667 e ec23643_8471_1_132 (ec23643_8471_1_537 e) (ec23643_8471_1_561 e) (ec23643_8471_1_701 e)))

private theorem ec23643_8471_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec23643_8471_1_537 e) ec23643_8471_1_276 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_383 ec23643_8471_1_389) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_675 e (ec23643_8471_1_537 e) ec23643_8471_1_276 ec23643_8471_1_383 ec23643_8471_1_389 (ec23643_8471_1_670 e ec23643_8471_1_132 (ec23643_8471_1_537 e) (ec23643_8471_1_561 e) (ec23643_8471_1_701 e)) (ec23643_8471_1_667 e ec23643_8471_1_156 ec23643_8471_1_276 (ec23643_8471_1_626 e) (ec23643_8471_1_700 e))

private theorem ec23643_8471_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_396 ec23643_8471_1_390) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_712 e (ec23643_8471_1_647 e)

private theorem ec23643_8471_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_8471_1_387 (ec23643_8471_1_364 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 10640) ec23643_8471_1_114 (ec23643_8471_1_542 e) (Nat.add ec23643_8471_1_453 ec23643_8471_1_448) ec23643_8471_1_387 (ec23643_8471_1_364 e) (Nat.add ec23643_8471_1_235 ec23643_8471_1_266) (ec23643_8471_1_148 ec23643_8471_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_8471_1_551 e) ec23643_8471_1_99 ec23643_8471_1_313 ec23643_8471_1_235 ec23643_8471_1_266 (ec23643_8471_1_550 e ec23643_8471_1_3 ec23643_8471_1_99 ec23643_8471_1_173 (ec23643_8471_1_662 e)) (ec23643_8471_1_555 e ec23643_8471_1_293 ec23643_8471_1_253 (nat_lit 64) (ec23643_8471_1_550 e ec23643_8471_1_27 ec23643_8471_1_293 ec23643_8471_1_316 (ec23643_8471_1_651 e)))) (ec23643_8471_1_548 e ec23643_8471_1_62 (ec23643_8471_1_364 e) ec23643_8471_1_450 (ec23643_8471_1_549 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_8471_1_558 e ec23643_8471_1_453 ec23643_8471_1_448 Bool.true Bool.true (ec23643_8471_1_558 e ec23643_8471_1_272 ec23643_8471_1_394 Bool.false Bool.true (ec23643_8471_1_557 e ec23643_8471_1_251 Bool.false (nat_lit 9) (ec23643_8471_1_554 e ec23643_8471_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_232 (nat_lit 0) (ec23643_8471_1_548 e ec23643_8471_1_3 ec23643_8471_1_99 ec23643_8471_1_173 (ec23643_8471_1_662 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_8471_1_551 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec23643_8471_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec23643_8471_1_557 e ec23643_8471_1_382 Bool.true (nat_lit 63) (ec23643_8471_1_552 e ec23643_8471_1_302 ec23643_8471_1_83 ec23643_8471_1_260 ec23643_8471_1_223 (ec23643_8471_1_556 e ec23643_8471_1_293 ec23643_8471_1_241 (nat_lit 10) (ec23643_8471_1_548 e ec23643_8471_1_27 ec23643_8471_1_293 ec23643_8471_1_316 (ec23643_8471_1_651 e))) (ec23643_8471_1_555 e ec23643_8471_1_49 ec23643_8471_1_176 (nat_lit 7) (ec23643_8471_1_682 e)) ec23643_8471_1_687))) (ec23643_8471_1_558 e ec23643_8471_1_395 ec23643_8471_1_256 Bool.false Bool.true (ec23643_8471_1_557 e ec23643_8471_1_380 Bool.false (nat_lit 9) (ec23643_8471_1_554 e ec23643_8471_1_85 (ec23643_8471_1_364 e) ec23643_8471_1_226 ec23643_8471_1_268 (ec23643_8471_1_556 e ec23643_8471_1_49 ec23643_8471_1_167 (nat_lit 200) (ec23643_8471_1_548 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec23643_8471_1_678 e))) (ec23643_8471_1_550 e ec23643_8471_1_62 (ec23643_8471_1_364 e) ec23643_8471_1_450 (ec23643_8471_1_549 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec23643_8471_1_85 (ec23643_8471_1_328 e) (ec23643_8471_1_364 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 812) ec23643_8471_1_67 (ec23643_8471_1_457 e) (Nat.add ec23643_8471_1_334 ec23643_8471_1_342) ec23643_8471_1_85 (ec23643_8471_1_328 e) (Nat.mul (nat_lit 200) ec23643_8471_1_138) (ec23643_8471_1_75 ec23643_8471_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_498 e) ec23643_8471_1_49 ec23643_8471_1_138 (nat_lit 200) (ec23643_8471_1_502 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_8471_1_649 e))) (ec23643_8471_1_505 e ec23643_8471_1_31 (ec23643_8471_1_328 e) (ec23643_8471_1_315 e) (ec23643_8471_1_501 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_498 e) ec23643_8471_1_334 ec23643_8471_1_342 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_498 e) ec23643_8471_1_308 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_8471_1_498 e) ec23643_8471_1_78 (ec23643_8471_1_96 e) ec23643_8471_1_168 ec23643_8471_1_194 (ec23643_8471_1_507 e ec23643_8471_1_49 ec23643_8471_1_123 (nat_lit 100) (ec23643_8471_1_505 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_8471_1_649 e))) (ec23643_8471_1_502 e ec23643_8471_1_9 (ec23643_8471_1_96 e) ec23643_8471_1_159 (ec23643_8471_1_612 e)) (ec23643_8471_1_648 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_8471_1_498 e) (ec23643_8471_1_150 e) (ec23643_8471_1_328 e) ec23643_8471_1_219 ec23643_8471_1_204 (ec23643_8471_1_507 e (ec23643_8471_1_96 e) ec23643_8471_1_189 (nat_lit 2) (ec23643_8471_1_505 e ec23643_8471_1_9 (ec23643_8471_1_96 e) ec23643_8471_1_159 (ec23643_8471_1_612 e))) (ec23643_8471_1_502 e ec23643_8471_1_31 (ec23643_8471_1_328 e) (ec23643_8471_1_315 e) (ec23643_8471_1_501 e)) (ec23643_8471_1_270 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec23643_8471_1_364 e) (ec23643_8471_1_328 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec23643_8471_1_300 e)))))) (ec23643_8471_1_557 e ec23643_8471_1_227 Bool.true (nat_lit 1551) (ec23643_8471_1_552 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_49 (nat_lit 0) ec23643_8471_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_8471_1_551 e)) (ec23643_8471_1_682 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec23643_8471_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec23643_8471_1_492) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_676 e ec23643_8471_1_492 Bool.false (nat_lit 65535) (ec23643_8471_1_711 e)

private theorem ec23643_8471_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_574 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_511 ec23643_8471_1_574) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_511 ec23643_8471_1_574 Bool.false Bool.false (ec23643_8471_1_714 e)

private theorem ec23643_8471_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_8471_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_478 e) ec23643_8471_1_86) (Nat.add ec23643_8471_1_397 ec23643_8471_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_8471_1_668 e) (ec23643_8471_1_478 e) ec23643_8471_1_86 ec23643_8471_1_397 ec23643_8471_1_350 (ec23643_8471_1_667 e ec23643_8471_1_209 (ec23643_8471_1_478 e) (ec23643_8471_1_642 e) (ec23643_8471_1_699 e)) (ec23643_8471_1_677 e (nat_lit 1048576) (ec23643_8471_1_707 e))

private theorem ec23643_8471_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_8471_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec23643_8471_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_388 ec23643_8471_1_349) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_8471_1_668 e) ec23643_8471_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec23643_8471_1_49) ec23643_8471_1_388 ec23643_8471_1_349 (ec23643_8471_1_670 e ec23643_8471_1_156 ec23643_8471_1_276 (ec23643_8471_1_626 e) (ec23643_8471_1_700 e)) (ec23643_8471_1_677 e (nat_lit 3) (ec23643_8471_1_707 e))

private theorem ec23643_8471_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_388 ec23643_8471_1_349) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_719 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec23643_8471_1_276 ec23643_8471_1_49 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 3)))

private theorem ec23643_8471_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.mul (Nat.succ (nat_lit 1)) ec23643_8471_1_490) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_676 e ec23643_8471_1_490 Bool.false (nat_lit 1) (ec23643_8471_1_720 e)

private theorem ec23643_8471_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_8471_1_336 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_8471_1_300 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_371 ec23643_8471_1_345) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_672 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_8471_1_300 e)) (ec23643_8471_1_336 e) ec23643_8471_1_371 ec23643_8471_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_668 e) (ec23643_8471_1_300 e) ec23643_8471_1_371 (ec23643_8471_1_667 e ec23643_8471_1_56 (ec23643_8471_1_300 e) (ec23643_8471_1_517 e) (ec23643_8471_1_702 e))) (ec23643_8471_1_667 e ec23643_8471_1_28 (ec23643_8471_1_336 e) (ec23643_8471_1_407 e) (ec23643_8471_1_703 e))

private theorem ec23643_8471_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_371 ec23643_8471_1_345) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_722 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec23643_8471_1_300 e))

private theorem ec23643_8471_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add ec23643_8471_1_519 ec23643_8471_1_560) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_8471_1_637 e ec23643_8471_1_519 ec23643_8471_1_560 Bool.true Bool.true (ec23643_8471_1_637 e ec23643_8471_1_454 ec23643_8471_1_297 Bool.false Bool.true (ec23643_8471_1_636 e ec23643_8471_1_446 Bool.false (nat_lit 99) (ec23643_8471_1_635 e ec23643_8471_1_299 (ec23643_8471_1_96 e) ec23643_8471_1_339 ec23643_8471_1_304 (ec23643_8471_1_630 e ec23643_8471_1_170 ec23643_8471_1_299 (ec23643_8471_1_570 e) (ec23643_8471_1_680 e)) (ec23643_8471_1_693 e) (ec23643_8471_1_449 e ec_h0))) (ec23643_8471_1_636 e ec23643_8471_1_279 Bool.true (nat_lit 9929) (ec23643_8471_1_638 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_49 (nat_lit 0) ec23643_8471_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_8471_1_627 e)) (ec23643_8471_1_697 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec23643_8471_1_637 e ec23643_8471_1_422 ec23643_8471_1_489 Bool.true Bool.false (ec23643_8471_1_638 e ec23643_8471_1_305 ec23643_8471_1_93 ec23643_8471_1_303 ec23643_8471_1_274 (ec23643_8471_1_633 e ec23643_8471_1_293 ec23643_8471_1_291 (nat_lit 100) (ec23643_8471_1_630 e ec23643_8471_1_39 ec23643_8471_1_293 (ec23643_8471_1_415 e) (ec23643_8471_1_694 e))) (ec23643_8471_1_634 e ec23643_8471_1_49 ec23643_8471_1_269 (nat_lit 70) (ec23643_8471_1_697 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2) (ec23643_8471_1_636 e ec23643_8471_1_473 Bool.false (nat_lit 99) (ec23643_8471_1_632 e ec23643_8471_1_283 ec23643_8471_1_299 ec23643_8471_1_365 ec23643_8471_1_353 (ec23643_8471_1_630 e ec23643_8471_1_231 ec23643_8471_1_283 (ec23643_8471_1_588 e) (ec23643_8471_1_631 e)) (ec23643_8471_1_629 e ec23643_8471_1_170 ec23643_8471_1_299 (ec23643_8471_1_570 e) (ec23643_8471_1_680 e)) ec23643_8471_1_287)))

private theorem ec23643_8471_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_506 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_494 ec23643_8471_1_506) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_494 ec23643_8471_1_506 Bool.false Bool.false (ec23643_8471_1_721 e)

private theorem ec23643_8471_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.mul (Nat.succ (nat_lit 131071)) ec23643_8471_1_461) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_676 e ec23643_8471_1_461 Bool.false (nat_lit 131071) (ec23643_8471_1_723 e)

private theorem ec23643_8471_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) ec23643_8471_1_641 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_627 e) (Nat.add ec23643_8471_1_610 ec23643_8471_1_641) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_8471_1_637 e ec23643_8471_1_610 ec23643_8471_1_641 Bool.true Bool.false (ec23643_8471_1_724 e ec_h0)

private theorem ec23643_8471_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec23643_8471_1_102 (ec23643_8471_1_348 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_344 ec23643_8471_1_338) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_675 e ec23643_8471_1_102 (ec23643_8471_1_348 e) ec23643_8471_1_344 ec23643_8471_1_338 (ec23643_8471_1_673 e ec23643_8471_1_49 ec23643_8471_1_320 (nat_lit 18446744073709551616) (ec23643_8471_1_670 e ec23643_8471_1_0 ec23643_8471_1_49 (ec23643_8471_1_360 e) (ec23643_8471_1_705 e))) (ec23643_8471_1_704 e)

private theorem ec23643_8471_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (Nat.add (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec23643_8471_1_367) (ec23643_8471_1_298 (nat_lit 1)))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) s → @LE.le Real Real.instLE (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) (ec23643_8471_1_298 (nat_lit 1)) (Nat.mul (nat_lit 2) ec23643_8471_1_367) (ec23643_8471_1_667 e (nat_lit 1) (ec23643_8471_1_306 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700921876)) (ec23643_8471_1_706 e)) (ec23643_8471_1_673 e (ec23643_8471_1_300 e) ec23643_8471_1_367 (nat_lit 2) (ec23643_8471_1_670 e ec23643_8471_1_56 (ec23643_8471_1_300 e) (ec23643_8471_1_517 e) (ec23643_8471_1_702 e)))

private theorem ec23643_8471_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (Nat.add (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) (Nat.mul (Nat.succ (nat_lit 65535)) (Nat.add (Nat.mul (nat_lit 2) ec23643_8471_1_367) (ec23643_8471_1_298 (nat_lit 1)))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) s → @LE.le Real Real.instLE (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_729 e (nat_lit 65535)

private theorem ec23643_8471_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) s → @LE.le Real Real.instLE (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_730 e ((by decide +kernel))

private theorem ec23643_8471_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921876) ec23643_8471_1_289 (ec23643_8471_1_665 e)) (Nat.add ec23643_8471_1_653 ec23643_8471_1_660) Bool.true → @LE.le Real Real.instLE (ec23643_8471_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_8471_1_300 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_731 e Bool.true

private theorem ec23643_8471_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_8471_1_487 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_478 e) ec23643_8471_1_86) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_405 ec23643_8471_1_493) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_675 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_8471_1_487 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_478 e) ec23643_8471_1_86) ec23643_8471_1_405 ec23643_8471_1_493 (ec23643_8471_1_673 e (ec23643_8471_1_487 e) ec23643_8471_1_400 (nat_lit 65536) (ec23643_8471_1_670 e ec23643_8471_1_245 (ec23643_8471_1_487 e) (ec23643_8471_1_654 e) (ec23643_8471_1_698 e))) (ec23643_8471_1_718 e)

private theorem ec23643_8471_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_405 ec23643_8471_1_493) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_733 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec23643_8471_1_478 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_8471_1_478 e) (ec23643_8471_1_564 e)))

private theorem ec23643_8471_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_483 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_559 ec23643_8471_1_483) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_559 ec23643_8471_1_483 Bool.true Bool.true (ec23643_8471_1_734 e)

private theorem ec23643_8471_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_516 ec23643_8471_1_488) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_708 e (ec23643_8471_1_726 e)

private theorem ec23643_8471_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) ec23643_8471_1_650 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_576 ec23643_8471_1_650) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_671 e ec23643_8471_1_576 ec23643_8471_1_650 Bool.false Bool.true (ec23643_8471_1_736 e)

private theorem ec23643_8471_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_494 ec23643_8471_1_506) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_725 e (ec23643_8471_1_716 e)

private theorem ec23643_8471_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_8471_1_668 e) (Nat.add ec23643_8471_1_511 ec23643_8471_1_574) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_8471_1_717 e (ec23643_8471_1_738 e)

private theorem ec23643_8471_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e)) → @LT.lt Real Real.instLT (ec23643_8471_1_530 e) ec23643_8471_1_276 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 ec23643_8471_1_276 (ec23643_8471_1_530 e) h

private theorem ec23643_8471_1_741_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 43200) ec23643_8471_1_248 (ec23643_8471_1_614 e) (Nat.add ec23643_8471_1_610 ec23643_8471_1_641) (ec23643_8471_1_727 e ec_h0 (ec23643_8471_1_637 e ec23643_8471_1_553 ec23643_8471_1_573 Bool.false Bool.false (ec23643_8471_1_637 e ec23643_8471_1_451 ec23643_8471_1_432 Bool.false Bool.false (ec23643_8471_1_636 e ec23643_8471_1_436 Bool.false (nat_lit 99) (ec23643_8471_1_632 e ec23643_8471_1_78 ec23643_8471_1_283 ec23643_8471_1_281 ec23643_8471_1_366 (ec23643_8471_1_633 e ec23643_8471_1_49 ec23643_8471_1_259 (nat_lit 100) (ec23643_8471_1_630 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43200)) (ec23643_8471_1_696 e))) (ec23643_8471_1_629 e ec23643_8471_1_231 ec23643_8471_1_283 (ec23643_8471_1_588 e) (ec23643_8471_1_631 e)) ec23643_8471_1_376)) (ec23643_8471_1_636 e ec23643_8471_1_427 Bool.false (nat_lit 99) (ec23643_8471_1_632 e (ec23643_8471_1_147 e) (ec23643_8471_1_329 e) ec23643_8471_1_324 ec23643_8471_1_278 (ec23643_8471_1_633 e (ec23643_8471_1_96 e) ec23643_8471_1_301 (nat_lit 3) (ec23643_8471_1_630 e ec23643_8471_1_58 (ec23643_8471_1_96 e) (ec23643_8471_1_512 e) (ec23643_8471_1_690 e))) (ec23643_8471_1_629 e ec23643_8471_1_2 (ec23643_8471_1_329 e) ec23643_8471_1_161 (ec23643_8471_1_695 e)) (ec23643_8471_1_271 e)))) (ec23643_8471_1_637 e ec23643_8471_1_455 ec23643_8471_1_515 Bool.false Bool.false (ec23643_8471_1_636 e ec23643_8471_1_447 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_8471_1_627 e) (ec23643_8471_1_328 e) (ec23643_8471_1_150 e) ec23643_8471_1_331 ec23643_8471_1_326 (ec23643_8471_1_630 e ec23643_8471_1_119 (ec23643_8471_1_328 e) (ec23643_8471_1_531 e) (ec23643_8471_1_686 e)) (ec23643_8471_1_634 e (ec23643_8471_1_96 e) ec23643_8471_1_304 (nat_lit 2) (ec23643_8471_1_693 e)) (ec23643_8471_1_270 e))) (ec23643_8471_1_636 e ec23643_8471_1_510 Bool.false (nat_lit 99) (ec23643_8471_1_635 e (ec23643_8471_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_328 e) ec23643_8471_1_311) ec23643_8471_1_277 ec23643_8471_1_440 (ec23643_8471_1_630 e ec23643_8471_1_2 (ec23643_8471_1_329 e) ec23643_8471_1_161 (ec23643_8471_1_695 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_8471_1_627 e) (ec23643_8471_1_328 e) ec23643_8471_1_311 ec23643_8471_1_323 ec23643_8471_1_307 (ec23643_8471_1_629 e ec23643_8471_1_119 (ec23643_8471_1_328 e) (ec23643_8471_1_531 e) (ec23643_8471_1_686 e)) (ec23643_8471_1_634 e ec23643_8471_1_293 ec23643_8471_1_294 (nat_lit 1) (ec23643_8471_1_629 e ec23643_8471_1_39 ec23643_8471_1_293 (ec23643_8471_1_415 e) (ec23643_8471_1_694 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec23643_8471_1_306 e) (ec23643_8471_1_300 e) ((ec23643_8471_1_258 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_284 (ec23643_8471_1_55 e) ec23643_8471_1_288 (ec23643_8471_1_15 e ec_h0))) (ec23643_8471_1_732 e (ec23643_8471_1_671 e ec23643_8471_1_653 ec23643_8471_1_660 Bool.true Bool.true (ec23643_8471_1_671 e ec23643_8471_1_546 ec23643_8471_1_625 Bool.true Bool.false (ec23643_8471_1_671 e ec23643_8471_1_509 ec23643_8471_1_374 Bool.true Bool.true (ec23643_8471_1_676 e ec23643_8471_1_504 Bool.true (nat_lit 1) (ec23643_8471_1_713 e (ec23643_8471_1_740 e h))) (ec23643_8471_1_676 e ec23643_8471_1_340 Bool.true (nat_lit 1208925819614629173657593) (ec23643_8471_1_675 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_49 (nat_lit 0) ec23643_8471_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_8471_1_668 e)) (ec23643_8471_1_707 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec23643_8471_1_739 e)) (ec23643_8471_1_737 e (ec23643_8471_1_709 e (ec23643_8471_1_735 e (ec23643_8471_1_676 e ec23643_8471_1_456 Bool.true (nat_lit 65535) (ec23643_8471_1_728 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec23643_8471_1_348 e) ec23643_8471_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_8471_1_348 e) ec23643_8471_1_102) (ec23643_8471_1_364 e) ec23643_8471_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 64) (ec23643_8471_1_336 e) ec23643_8471_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 95294582732) ec23643_8471_1_43 (ec23643_8471_1_420 e) (Nat.add ec23643_8471_1_290 ec23643_8471_1_200) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_8471_1_348 e) (nat_lit 0) ec23643_8471_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_8471_1_441 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_441 e) (ec23643_8471_1_336 e) ec23643_8471_1_106 (ec23643_8471_1_439 e ec23643_8471_1_21 (ec23643_8471_1_336 e) ec23643_8471_1_160 (ec23643_8471_1_437 e))) (nat_lit 1279) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_441 e) ec23643_8471_1_290 ec23643_8471_1_200 Bool.true Bool.true (ec23643_8471_1_442 e (ec23643_8471_1_355 e) ec23643_8471_1_137 ec23643_8471_1_184 ec23643_8471_1_116 (ec23643_8471_1_443 e (ec23643_8471_1_336 e) ec23643_8471_1_143 (nat_lit 1280) (ec23643_8471_1_438 e ec23643_8471_1_21 (ec23643_8471_1_336 e) ec23643_8471_1_160 (ec23643_8471_1_437 e))) (ec23643_8471_1_443 e ec23643_8471_1_49 ec23643_8471_1_74 (nat_lit 23823644403) (ec23643_8471_1_438 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294582732)) (ec23643_8471_1_577 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 95294587852) ec23643_8471_1_73 (ec23643_8471_1_520 e) (Nat.add ec23643_8471_1_352 ec23643_8471_1_363) (ec23643_8471_1_355 e) ec23643_8471_1_137 (Nat.mul (nat_lit 1280) ec23643_8471_1_165) ec23643_8471_1_191 (ec23643_8471_1_538 e (ec23643_8471_1_336 e) ec23643_8471_1_165 (nat_lit 1280) (ec23643_8471_1_536 e ec23643_8471_1_19 (ec23643_8471_1_336 e) ec23643_8471_1_185 (ec23643_8471_1_643 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_535 e) ec23643_8471_1_77 ec23643_8471_1_191 (ec23643_8471_1_538 e ec23643_8471_1_49 ec23643_8471_1_130 (nat_lit 23823644403) (ec23643_8471_1_536 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294587852)) (ec23643_8471_1_657 e)))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_535 e) ec23643_8471_1_352 ec23643_8471_1_363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_535 e) (ec23643_8471_1_379 e) ec23643_8471_1_137 ec23643_8471_1_247 ec23643_8471_1_187 (ec23643_8471_1_539 e (ec23643_8471_1_368 e) ec23643_8471_1_216 (nat_lit 1280) (ec23643_8471_1_534 e ec23643_8471_1_40 (ec23643_8471_1_368 e) (ec23643_8471_1_421 e) (ec23643_8471_1_533 e))) (ec23643_8471_1_539 e ec23643_8471_1_49 ec23643_8471_1_115 (nat_lit 23823644403) (ec23643_8471_1_534 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294587852)) (ec23643_8471_1_657 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 95294602240) ec23643_8471_1_126 (ec23643_8471_1_586 e) (Nat.add ec23643_8471_1_384 ec23643_8471_1_525) (ec23643_8471_1_379 e) ec23643_8471_1_137 (Nat.mul (nat_lit 1280) ec23643_8471_1_264) ec23643_8471_1_230 (ec23643_8471_1_596 e (ec23643_8471_1_368 e) ec23643_8471_1_264 (nat_lit 1280) (ec23643_8471_1_593 e ec23643_8471_1_61 (ec23643_8471_1_368 e) (ec23643_8471_1_566 e) (ec23643_8471_1_589 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_592 e) ec23643_8471_1_77 ec23643_8471_1_230 (ec23643_8471_1_609 e (nat_lit 23823644403) (ec23643_8471_1_688 e))) (nat_lit 0) ((by decide +kernel)) (ec23643_8471_1_597 e ec23643_8471_1_384 ec23643_8471_1_525 Bool.true Bool.true (ec23643_8471_1_598 e ec23643_8471_1_373 Bool.true (nat_lit 1279) (ec23643_8471_1_595 e ec23643_8471_1_92 (ec23643_8471_1_335 e) ec23643_8471_1_215 ec23643_8471_1_246 (ec23643_8471_1_594 e ec23643_8471_1_49 ec23643_8471_1_186 (nat_lit 18612224) (ec23643_8471_1_590 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294602240)) (ec23643_8471_1_685 e))) (ec23643_8471_1_593 e ec23643_8471_1_41 (ec23643_8471_1_335 e) (ec23643_8471_1_518 e) (ec23643_8471_1_663 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec23643_8471_1_92 (ec23643_8471_1_306 e) (ec23643_8471_1_335 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 78905348) ec23643_8471_1_64 (ec23643_8471_1_514 e) (Nat.add ec23643_8471_1_375 ec23643_8471_1_409) ec23643_8471_1_92 (ec23643_8471_1_306 e) (Nat.mul (nat_lit 18612224) ec23643_8471_1_158) (ec23643_8471_1_89 (nat_lit 1)) (ec23643_8471_1_545 e (nat_lit 18612224) (ec23643_8471_1_656 e)) (ec23643_8471_1_526 e (nat_lit 1) (ec23643_8471_1_306 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78905348)) (ec23643_8471_1_655 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_523 e) ec23643_8471_1_375 ec23643_8471_1_409 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_523 e) ec23643_8471_1_351 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_8471_1_523 e) ec23643_8471_1_98 (ec23643_8471_1_329 e) ec23643_8471_1_202 ec23643_8471_1_205 (ec23643_8471_1_528 e ec23643_8471_1_49 ec23643_8471_1_154 (nat_lit 300) (ec23643_8471_1_526 e ec23643_8471_1_7 ec23643_8471_1_49 (ec23643_8471_1_356 e) (ec23643_8471_1_640 e))) (ec23643_8471_1_521 e ec23643_8471_1_30 (ec23643_8471_1_329 e) (ec23643_8471_1_408 e) (ec23643_8471_1_524 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 1216) ec23643_8471_1_66 (ec23643_8471_1_459 e) (Nat.add ec23643_8471_1_361 ec23643_8471_1_337) ec23643_8471_1_98 (ec23643_8471_1_329 e) (Nat.mul (nat_lit 300) ec23643_8471_1_127) (ec23643_8471_1_97 ec23643_8471_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_497 e) ec23643_8471_1_49 ec23643_8471_1_127 (nat_lit 300) (ec23643_8471_1_500 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_8471_1_652 e))) (ec23643_8471_1_499 e ec23643_8471_1_12 (ec23643_8471_1_329 e) ec23643_8471_1_166 (ec23643_8471_1_611 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_497 e) ec23643_8471_1_361 ec23643_8471_1_337 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_497 e) ec23643_8471_1_330 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_8471_1_497 e) ec23643_8471_1_78 (ec23643_8471_1_96 e) ec23643_8471_1_163 ec23643_8471_1_211 (ec23643_8471_1_508 e ec23643_8471_1_49 ec23643_8471_1_139 (nat_lit 100) (ec23643_8471_1_499 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_8471_1_652 e))) (ec23643_8471_1_500 e ec23643_8471_1_29 (ec23643_8471_1_96 e) (ec23643_8471_1_416 e) (ec23643_8471_1_503 e)) (ec23643_8471_1_648 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_8471_1_497 e) (ec23643_8471_1_147 e) (ec23643_8471_1_329 e) ec23643_8471_1_242 ec23643_8471_1_198 (ec23643_8471_1_508 e (ec23643_8471_1_96 e) ec23643_8471_1_236 (nat_lit 3) (ec23643_8471_1_499 e ec23643_8471_1_29 (ec23643_8471_1_96 e) (ec23643_8471_1_416 e) (ec23643_8471_1_503 e))) (ec23643_8471_1_500 e ec23643_8471_1_12 (ec23643_8471_1_329 e) ec23643_8471_1_166 (ec23643_8471_1_611 e)) (ec23643_8471_1_271 e)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_8471_1_329 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_306 e) ec23643_8471_1_86) ec23643_8471_1_244 ec23643_8471_1_309 (ec23643_8471_1_528 e (ec23643_8471_1_329 e) ec23643_8471_1_206 (nat_lit 65536) (ec23643_8471_1_526 e ec23643_8471_1_30 (ec23643_8471_1_329 e) (ec23643_8471_1_408 e) (ec23643_8471_1_524 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_8471_1_523 e) (ec23643_8471_1_306 e) ec23643_8471_1_86 ec23643_8471_1_109 ec23643_8471_1_222 (ec23643_8471_1_521 e (nat_lit 1) (ec23643_8471_1_306 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78905348)) (ec23643_8471_1_655 e)) (ec23643_8471_1_545 e (nat_lit 1048576) (ec23643_8471_1_656 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec23643_8471_1_306 e)).2.1 ((ec23643_8471_1_255 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec23643_8471_1_14 e)).1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec23643_8471_1_335 e) (ec23643_8471_1_306 e) (ec23643_8471_1_318 e))))) (ec23643_8471_1_597 e ec23643_8471_1_372 ec23643_8471_1_445 Bool.true Bool.false (ec23643_8471_1_595 e (ec23643_8471_1_491 e) ec23643_8471_1_81 ec23643_8471_1_240 ec23643_8471_1_228 (ec23643_8471_1_594 e (ec23643_8471_1_487 e) ec23643_8471_1_203 (nat_lit 1280) (ec23643_8471_1_590 e ec23643_8471_1_8 (ec23643_8471_1_487 e) ec23643_8471_1_155 (ec23643_8471_1_683 e))) (ec23643_8471_1_609 e (nat_lit 2317) (ec23643_8471_1_688 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 246280) ec23643_8471_1_107 (ec23643_8471_1_613 e) (Nat.add ec23643_8471_1_393 ec23643_8471_1_529) (ec23643_8471_1_491 e) ec23643_8471_1_81 (Nat.mul (nat_lit 1280) ec23643_8471_1_261) (Nat.mul (nat_lit 2317) ec23643_8471_1_182) (ec23643_8471_1_623 e (ec23643_8471_1_487 e) ec23643_8471_1_261 (nat_lit 1280) (ec23643_8471_1_617 e ec23643_8471_1_68 (ec23643_8471_1_487 e) (ec23643_8471_1_568 e) (ec23643_8471_1_615 e))) (ec23643_8471_1_622 e ec23643_8471_1_49 ec23643_8471_1_182 (nat_lit 2317) (ec23643_8471_1_618 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 246280)) (ec23643_8471_1_689 e))) (nat_lit 9) ((by decide +kernel)) (ec23643_8471_1_620 e ec23643_8471_1_393 ec23643_8471_1_529 Bool.true Bool.true (ec23643_8471_1_624 e ec23643_8471_1_381 Bool.true (nat_lit 1279) (ec23643_8471_1_621 e ec23643_8471_1_129 ec23643_8471_1_46 ec23643_8471_1_224 ec23643_8471_1_265 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_8471_1_616 e) ec23643_8471_1_83 ec23643_8471_1_224 (ec23643_8471_1_639 e (nat_lit 7) (ec23643_8471_1_691 e))) (ec23643_8471_1_623 e ec23643_8471_1_23 ec23643_8471_1_239 (nat_lit 10) (ec23643_8471_1_617 e ec23643_8471_1_32 ec23643_8471_1_23 (ec23643_8471_1_562 e) (ec23643_8471_1_679 e))) (ec23643_8471_1_135 ec23643_8471_1_378 (Nat.add ec23643_8471_1_343 ec23643_8471_1_357) ec23643_8471_1_129 ec23643_8471_1_46 ec23643_8471_1_195 ec23643_8471_1_217 (ec23643_8471_1_419 ec23643_8471_1_49 ec23643_8471_1_142 (nat_lit 7) (ec23643_8471_1_412 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_8471_1_608)) (ec23643_8471_1_419 ec23643_8471_1_23 ec23643_8471_1_199 (nat_lit 10) (ec23643_8471_1_412 ec23643_8471_1_16 ec23643_8471_1_23 ec23643_8471_1_190 ec23643_8471_1_565)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec23643_8471_1_411 ec23643_8471_1_343 ec23643_8471_1_357 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_8471_1_411 ec23643_8471_1_53 ec23643_8471_1_83 ec23643_8471_1_243 ec23643_8471_1_171 (ec23643_8471_1_419 ec23643_8471_1_24 ec23643_8471_1_218 (nat_lit 10) (ec23643_8471_1_412 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_285 ec23643_8471_1_410)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_8471_1_411 ec23643_8471_1_49 ec23643_8471_1_131 (nat_lit 7) (ec23643_8471_1_413 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_8471_1_608)) (ec23643_8471_1_135 ec23643_8471_1_433 (Nat.add ec23643_8471_1_333 ec23643_8471_1_358) ec23643_8471_1_53 ec23643_8471_1_83 (Nat.mul (nat_lit 10) ec23643_8471_1_225) ec23643_8471_1_195 (ec23643_8471_1_481 ec23643_8471_1_24 ec23643_8471_1_225 (nat_lit 10) (ec23643_8471_1_467 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_401 ec23643_8471_1_463)) (ec23643_8471_1_479 ec23643_8471_1_49 ec23643_8471_1_142 (nat_lit 7) (ec23643_8471_1_474 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_8471_1_646)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec23643_8471_1_466 ec23643_8471_1_333 ec23643_8471_1_358 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_8471_1_466 ec23643_8471_1_302 ec23643_8471_1_83 ec23643_8471_1_217 ec23643_8471_1_171 (ec23643_8471_1_479 ec23643_8471_1_293 ec23643_8471_1_199 (nat_lit 10) (ec23643_8471_1_474 ec23643_8471_1_16 ec23643_8471_1_293 ec23643_8471_1_190 ec23643_8471_1_599)) (ec23643_8471_1_481 ec23643_8471_1_49 ec23643_8471_1_131 (nat_lit 7) (ec23643_8471_1_467 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_8471_1_646)) ec23643_8471_1_687) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec23643_8471_1_466 ec23643_8471_1_321 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 ec23643_8471_1_466 ec23643_8471_1_24 ec23643_8471_1_293 ec23643_8471_1_218 ec23643_8471_1_196 (ec23643_8471_1_474 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_401 ec23643_8471_1_463) (ec23643_8471_1_467 ec23643_8471_1_16 ec23643_8471_1_293 ec23643_8471_1_190 ec23643_8471_1_599) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec23643_8471_1_411 ec23643_8471_1_332 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec23643_8471_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_8471_1_24) ec23643_8471_1_23 ec23643_8471_1_225 ec23643_8471_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec23643_8471_1_411 ec23643_8471_1_24 ec23643_8471_1_225 (ec23643_8471_1_413 ec23643_8471_1_33 ec23643_8471_1_24 ec23643_8471_1_285 ec23643_8471_1_410)) (ec23643_8471_1_413 ec23643_8471_1_16 ec23643_8471_1_23 ec23643_8471_1_190 ec23643_8471_1_565) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)))))))) (ec23643_8471_1_620 e ec23643_8471_1_386 ec23643_8471_1_444 Bool.true Bool.false (ec23643_8471_1_624 e ec23643_8471_1_369 Bool.true (nat_lit 9) (ec23643_8471_1_621 e (ec23643_8471_1_543 e) ec23643_8471_1_80 ec23643_8471_1_250 ec23643_8471_1_214 (ec23643_8471_1_622 e (ec23643_8471_1_541 e) ec23643_8471_1_207 (nat_lit 1280) (ec23643_8471_1_618 e ec23643_8471_1_5 (ec23643_8471_1_541 e) ec23643_8471_1_172 (ec23643_8471_1_684 e))) (ec23643_8471_1_639 e (nat_lit 1421) (ec23643_8471_1_691 e)) (ec23643_8471_1_144 (ec23643_8471_1_575 e) ec23643_8471_1_458 (ec23643_8471_1_543 e) ec23643_8471_1_80 ec23643_8471_1_212 ec23643_8471_1_181 (ec23643_8471_1_583 e (ec23643_8471_1_541 e) ec23643_8471_1_183 (nat_lit 1280) (ec23643_8471_1_578 e ec23643_8471_1_11 (ec23643_8471_1_541 e) ec23643_8471_1_169 (ec23643_8471_1_659 e))) (ec23643_8471_1_585 e ec23643_8471_1_49 ec23643_8471_1_104 (nat_lit 1421) (ec23643_8471_1_579 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15924)) (ec23643_8471_1_681 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_582 e) ec23643_8471_1_347 ec23643_8471_1_362 Bool.true Bool.true (ec23643_8471_1_584 e ec23643_8471_1_312 ec23643_8471_1_80 ec23643_8471_1_238 ec23643_8471_1_175 (ec23643_8471_1_585 e ec23643_8471_1_292 ec23643_8471_1_220 (nat_lit 1280) (ec23643_8471_1_579 e ec23643_8471_1_34 ec23643_8471_1_292 (ec23643_8471_1_563 e) (ec23643_8471_1_581 e))) (ec23643_8471_1_583 e ec23643_8471_1_49 ec23643_8471_1_111 (nat_lit 1421) (ec23643_8471_1_578 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15924)) (ec23643_8471_1_681 e))) (ec23643_8471_1_144 ec23643_8471_1_434 ec23643_8471_1_458 ec23643_8471_1_312 ec23643_8471_1_80 ec23643_8471_1_212 ec23643_8471_1_181 (ec23643_8471_1_486 ec23643_8471_1_292 ec23643_8471_1_183 (nat_lit 1280) (ec23643_8471_1_477 ec23643_8471_1_11 ec23643_8471_1_292 ec23643_8471_1_169 ec23643_8471_1_601)) (ec23643_8471_1_484 ec23643_8471_1_49 ec23643_8471_1_104 (nat_lit 1421) (ec23643_8471_1_472 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15924)) ec23643_8471_1_644)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec23643_8471_1_465 ec23643_8471_1_347 ec23643_8471_1_362 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_8471_1_465 ec23643_8471_1_51 ec23643_8471_1_80 ec23643_8471_1_238 ec23643_8471_1_175 (ec23643_8471_1_484 ec23643_8471_1_22 ec23643_8471_1_220 (nat_lit 1280) (ec23643_8471_1_472 ec23643_8471_1_34 ec23643_8471_1_22 ec23643_8471_1_399 ec23643_8471_1_464)) (ec23643_8471_1_486 ec23643_8471_1_49 ec23643_8471_1_111 (nat_lit 1421) (ec23643_8471_1_477 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15924)) ec23643_8471_1_644)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435 (Nat.add ec23643_8471_1_359 ec23643_8471_1_385) ec23643_8471_1_51 ec23643_8471_1_80 (Nat.mul (nat_lit 1280) ec23643_8471_1_210) (Nat.mul (nat_lit 1421) ec23643_8471_1_145) (ec23643_8471_1_482 ec23643_8471_1_22 ec23643_8471_1_210 (nat_lit 1280) (ec23643_8471_1_471 ec23643_8471_1_37 ec23643_8471_1_22 ec23643_8471_1_403 ec23643_8471_1_469)) (ec23643_8471_1_485 ec23643_8471_1_49 ec23643_8471_1_145 (nat_lit 1421) (ec23643_8471_1_468 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37848)) ec23643_8471_1_645)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec23643_8471_1_475 ec23643_8471_1_359 ec23643_8471_1_385 Bool.true Bool.false (ec23643_8471_1_480 ec23643_8471_1_319 Bool.true (nat_lit 405) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_8471_1_475 ec23643_8471_1_302 ec23643_8471_1_83 ec23643_8471_1_234 ec23643_8471_1_174 (ec23643_8471_1_485 ec23643_8471_1_293 ec23643_8471_1_197 (nat_lit 10) (ec23643_8471_1_468 ec23643_8471_1_17 ec23643_8471_1_293 ec23643_8471_1_192 ec23643_8471_1_600)) (ec23643_8471_1_482 ec23643_8471_1_49 ec23643_8471_1_117 (nat_lit 7) (ec23643_8471_1_471 (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37848)) ec23643_8471_1_645)) ec23643_8471_1_687)) (ec23643_8471_1_480 ec23643_8471_1_370 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec23643_8471_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_8471_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_8471_1_293) ec23643_8471_1_252 ec23643_8471_1_213 (ec23643_8471_1_485 ec23643_8471_1_22 ec23643_8471_1_208 (nat_lit 256) (ec23643_8471_1_468 ec23643_8471_1_37 ec23643_8471_1_22 ec23643_8471_1_403 ec23643_8471_1_469)) (ec23643_8471_1_482 ec23643_8471_1_293 ec23643_8471_1_164 (nat_lit 406) (ec23643_8471_1_471 ec23643_8471_1_17 ec23643_8471_1_293 ec23643_8471_1_192 ec23643_8471_1_600)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec23643_8471_1_465 ec23643_8471_1_325 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 ec23643_8471_1_465 ec23643_8471_1_292 ec23643_8471_1_22 ec23643_8471_1_179 ec23643_8471_1_221 (ec23643_8471_1_472 ec23643_8471_1_11 ec23643_8471_1_292 ec23643_8471_1_169 ec23643_8471_1_601) (ec23643_8471_1_477 ec23643_8471_1_34 ec23643_8471_1_22 ec23643_8471_1_399 ec23643_8471_1_464) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec23643_8471_1_276 Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 3)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_582 e) ec23643_8471_1_325 Bool.true (nat_lit 1279) (ec23643_8471_1_584 e (ec23643_8471_1_541 e) ec23643_8471_1_292 ec23643_8471_1_179 ec23643_8471_1_221 (ec23643_8471_1_579 e ec23643_8471_1_11 (ec23643_8471_1_541 e) ec23643_8471_1_169 (ec23643_8471_1_659 e)) (ec23643_8471_1_578 e ec23643_8471_1_34 ec23643_8471_1_292 (ec23643_8471_1_563 e) (ec23643_8471_1_581 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec23643_8471_1_537 e) ec23643_8471_1_276 (ec23643_8471_1_740 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec23643_8471_1_35 (ec23643_8471_1_587 e) (Nat.add ec23643_8471_1_180 ec23643_8471_1_282) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_8471_1_537 e) (nat_lit 0) (ec23643_8471_1_47 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_8471_1_602 e)) (ec23643_8471_1_606 e (nat_lit 1) (ec23643_8471_1_537 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_8471_1_664 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_8471_1_602 e) ec23643_8471_1_180 ec23643_8471_1_282 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_8471_1_602 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_8471_1_478 e) (nat_lit 0) ec23643_8471_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_8471_1_602 e)) (ec23643_8471_1_605 e ec23643_8471_1_18 (ec23643_8471_1_478 e) (ec23643_8471_1_544 e) (ec23643_8471_1_603 e)) (ec23643_8471_1_564 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_8471_1_602 e) (ec23643_8471_1_478 e) (ec23643_8471_1_540 e) ec23643_8471_1_125 ec23643_8471_1_118 (ec23643_8471_1_606 e ec23643_8471_1_18 (ec23643_8471_1_478 e) (ec23643_8471_1_544 e) (ec23643_8471_1_603 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_8471_1_602 e) (ec23643_8471_1_537 e) ec23643_8471_1_65 (nat_lit 2) (ec23643_8471_1_605 e (nat_lit 1) (ec23643_8471_1_537 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_8471_1_664 e))) (ec23643_8471_1_647 e))))))))))) (ec23643_8471_1_624 e ec23643_8471_1_431 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_8471_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_8471_1_487 e) ec23643_8471_1_23) (ec23643_8471_1_541 e) ec23643_8471_1_391 ec23643_8471_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec23643_8471_1_616 e) (ec23643_8471_1_487 e) ec23643_8471_1_23 ec23643_8471_1_267 ec23643_8471_1_237 (ec23643_8471_1_618 e ec23643_8471_1_68 (ec23643_8471_1_487 e) (ec23643_8471_1_568 e) (ec23643_8471_1_615 e)) (ec23643_8471_1_618 e ec23643_8471_1_32 ec23643_8471_1_23 (ec23643_8471_1_562 e) (ec23643_8471_1_679 e))) (ec23643_8471_1_617 e ec23643_8471_1_5 (ec23643_8471_1_541 e) ec23643_8471_1_172 (ec23643_8471_1_684 e)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_8471_1_537 e) (ec23643_8471_1_478 e) Bool.false (nat_lit 1) (nat_lit 2) (ec23643_8471_1_567 e) ((by decide +kernel))).1 (ec23643_8471_1_564 e)))))))) (ec23643_8471_1_598 e ec23643_8471_1_430 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_8471_1_592 e) (ec23643_8471_1_460 e) (ec23643_8471_1_487 e) ec23643_8471_1_392 ec23643_8471_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec23643_8471_1_592 e) (ec23643_8471_1_335 e) (ec23643_8471_1_368 e) ec23643_8471_1_249 ec23643_8471_1_262 (ec23643_8471_1_590 e ec23643_8471_1_41 (ec23643_8471_1_335 e) (ec23643_8471_1_518 e) (ec23643_8471_1_663 e)) (ec23643_8471_1_590 e ec23643_8471_1_61 (ec23643_8471_1_368 e) (ec23643_8471_1_566 e) (ec23643_8471_1_589 e))) (ec23643_8471_1_593 e ec23643_8471_1_8 (ec23643_8471_1_487 e) ec23643_8471_1_155 (ec23643_8471_1_683 e)) (ec23643_8471_1_607 e))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_535 e) ec23643_8471_1_322 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_8471_1_535 e) (ec23643_8471_1_336 e) (ec23643_8471_1_368 e) ec23643_8471_1_188 ec23643_8471_1_201 (ec23643_8471_1_534 e ec23643_8471_1_19 (ec23643_8471_1_336 e) ec23643_8471_1_185 (ec23643_8471_1_643 e)) (ec23643_8471_1_536 e ec23643_8471_1_40 (ec23643_8471_1_368 e) (ec23643_8471_1_421 e) (ec23643_8471_1_533 e)) (ec23643_8471_1_354 e)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_8471_1_441 e) ec23643_8471_1_133 Bool.true (nat_lit 23823644402) (ec23643_8471_1_442 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_8471_1_49 (nat_lit 0) ec23643_8471_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_8471_1_441 e)) (ec23643_8471_1_439 e (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294582732)) (ec23643_8471_1_577 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))) (ec23643_8471_1_715 e ec_h0)))))))))))))))) ((by decide +kernel))

/-! ## The mobile obstruction -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_8471_1_741_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_8471_1_741_s841_oai
