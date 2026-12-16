-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19025_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:12:54.458596+00:00
-- url     : https://prove2.me/submissions/17f19ccf-d23c-483c-8002-cc8e0a6d96ed

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_5f.hex_ca.Def_OAIQ841OZ023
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
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_7b.hex_e7.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19022_s841
import Theorems.hex_93.hex_c4.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19023_s841
import Theorems.hex_12.hex_df.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19024_s841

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

private theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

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

theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem logTwo : Scale (L true 2) 1 false 1 1 := by norm_num [Scale, sgn, L_eq, den]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)
theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y

end OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.PolyAction.Mon.homogEquiv_apply _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one _root_.OAI.NumberTheory.Transcendence.PolyAction.evalVec_apply_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ : Type*} {d : ℕ}

namespace Mon

theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le

theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf

end Mon

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

private theorem ec53842_1252_1_333 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false

private theorem ec53842_1252_1_336 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_199 ι ec_h0)

private theorem ec53842_1252_1_342 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false

private theorem ec53842_1252_1_345 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ (ec53842_1252_1_336 ι ec_h0).1

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_520 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  ec53842_1252_1_333 (nat_lit 0)

private theorem ec53842_1252_1_564 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  ec53842_1252_1_520 (nat_lit 0)

private theorem ec53842_1252_1_577 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  ec53842_1252_1_342 (nat_lit 0) (nat_lit 0)

private theorem ec53842_1252_1_587 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) y) :=
  ec53842_1252_1_520 (nat_lit 64)

private theorem ec53842_1252_1_595 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec53842_1252_1_482 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_1252_1_482

private theorem ec53842_1252_1_627 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec53842_1252_1_520 (nat_lit 1)

private theorem ec53842_1252_1_653 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s ec53842_1252_1_519 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_742 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_776 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_789 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_794 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_1252_1_378 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_803 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s ec53842_1252_1_378 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_826 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_845 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_519 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_850 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_994 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.true ec53842_1252_1_576

private theorem ec53842_1252_1_1010 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1050 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1057 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s ec53842_1252_1_744 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1061 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_1252_1_708 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1096 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s ec53842_1252_1_647 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1153 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_802), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 s ec53842_1252_1_802 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4835703278458516699086852) ec53842_1252_1_802

private theorem ec53842_1252_1_1173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1245 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_802) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_802 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4835703278458516699086852) ec53842_1252_1_802

private theorem ec53842_1252_1_1249 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec53842_1252_1_879 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec53842_1252_1_879 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec53842_1252_1_879

private theorem ec53842_1252_1_1257 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_802) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_802 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4835703278458516699086852) ec53842_1252_1_802

private theorem ec53842_1252_1_1259 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_802) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4835703278458516699086852) ec53842_1252_1_802

private theorem ec53842_1252_1_1261 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec53842_1252_1_802) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4835703278458516699086852) ec53842_1252_1_802

private theorem ec53842_1252_1_1266 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec53842_1252_1_647 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1275 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1282 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1290 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_1252_1_914 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_1252_1_914 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_1252_1_914

private theorem ec53842_1252_1_1307 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s ec53842_1252_1_708 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1315 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 → @LT.lt Real Real.instLT ec53842_1252_1_923 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923

private theorem ec53842_1252_1_1321 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 → @LE.le Real Real.instLE ec53842_1252_1_859 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859

private theorem ec53842_1252_1_1414 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1439 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1444 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec53842_1252_1_1181 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1472 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s ec53842_1252_1_1181 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1475 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1522 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec53842_1252_1_1181 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1530 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1066 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1556 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1568 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec53842_1252_1_1221 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1590 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1592 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8388872) ec53842_1252_1_1066 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1635 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1665 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s ec53842_1252_1_1221 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1675 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1066 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1704 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s ec53842_1252_1_1066 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1758 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1799 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  ec53842_1252_1_564 ec53842_1252_1_576

private theorem ec53842_1252_1_1806 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true)

private theorem ec53842_1252_1_1812 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  ec53842_1252_1_333 (nat_lit 1) (nat_lit 0) ec53842_1252_1_576

private theorem ec53842_1252_1_1813 :
    @LE.le Real Real.instLE ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true)

private theorem ec53842_1252_1_2299 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_1252_1_927 ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LE.le Real Real.instLE ec53842_1252_1_927 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec53842_1252_1_927 ec53842_1252_1_576

private theorem ec53842_1252_1_2929 :
    @Eq Real ec53842_1252_1_923 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_1252_1_923 ec53842_1252_1_576 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_482)

private theorem ec53842_1252_1_3157 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_927) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_927 ec53842_1252_1_576 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_503)

private theorem ec53842_1252_1_3890 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2622 ec53842_1252_1_576 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_3977 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2752) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2752 ec53842_1252_1_576 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec53842_1252_1_4053 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_923 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2929

private theorem ec53842_1252_1_4609 :
    @LE.le Real Real.instLE ec53842_1252_1_927 ec53842_1252_1_576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_927 ec53842_1252_1_576 ec53842_1252_1_3157

private theorem ec53842_1252_1_4869 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  ec53842_1252_1_742 ec53842_1252_1_4322

private theorem ec53842_1252_1_4879 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_519 ec53842_1252_1_4322 :=
  ec53842_1252_1_653 ec53842_1252_1_4322

private theorem ec53842_1252_1_4883 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  ec53842_1252_1_776 ec53842_1252_1_4322

private theorem ec53842_1252_1_4943 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_4884

private theorem ec53842_1252_1_4945 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_4884

private theorem ec53842_1252_1_5744 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_5645 ι ec_h0 C c) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5769 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_5645 ι ec_h0 C c) → @LE.le Real Real.instLE x (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5771 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_5645 ι ec_h0 C c) → @LE.le Real Real.instLE y (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5805 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_5645 ι ec_h0 C c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_5645 ι ec_h0 C c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_5645 ι ec_h0 C c)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec53842_1252_1_5645 ι ec_h0 C c) (nat_lit 1048576)

private theorem ec53842_1252_1_5807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5847 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) n x → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) x :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5857 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5891 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_927 :=
  ec53842_1252_1_976 ec53842_1252_1_927 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_927 ec53842_1252_1_576 ec53842_1252_1_3157)

private theorem ec53842_1252_1_6107 :
    @LE.le Real Real.instLE ec53842_1252_1_958 ec53842_1252_1_2622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2622 ec53842_1252_1_958 ec53842_1252_1_3890

private theorem ec53842_1252_1_6147 :
    @LE.le Real Real.instLE ec53842_1252_1_2752 ec53842_1252_1_576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_3977

private theorem ec53842_1252_1_6167 :
    @LE.le Real Real.instLE ec53842_1252_1_576 ec53842_1252_1_2752 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_3977

private theorem ec53842_1252_1_7107 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_803 (ec53842_1252_1_6656 ι ec_h0 C c)

private theorem ec53842_1252_1_7118 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_755 (ec53842_1252_1_6656 ι ec_h0 C c)

private theorem ec53842_1252_1_7130 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_789 (ec53842_1252_1_6656 ι ec_h0 C c)

private theorem ec53842_1252_1_7811 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2752 :=
  ec53842_1252_1_976 ec53842_1252_1_2752 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 ec53842_1252_1_6167

private theorem ec53842_1252_1_8302 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1117 (ec53842_1252_1_8014 ι ec_h0 C c)

private theorem ec53842_1252_1_8306 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) d t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1109 (ec53842_1252_1_8014 ι ec_h0 C c)

private theorem ec53842_1252_1_8315 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1201 (ec53842_1252_1_8014 ι ec_h0 C c)

private theorem ec53842_1252_1_8316 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1307 (ec53842_1252_1_8014 ι ec_h0 C c)

private theorem ec53842_1252_1_8343 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_8317 ι ec_h0 C c)

private theorem ec53842_1252_1_8347 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_8317 ι ec_h0 C c) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_8317 ι ec_h0 C c)

private theorem ec53842_1252_1_8685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4883 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_1686 :=
  ec53842_1252_1_850 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4869 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_9536 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE ec53842_1252_1_3781 (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5769 ι ec_h0 C c ec53842_1252_1_3781 (ec53842_1252_1_2910 ι ec_h0 C c) (ec53842_1252_1_5744 ι ec_h0 C c)

private theorem ec53842_1252_1_9539 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_2910 ι ec_h0 C c) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5771 ι ec_h0 C c ec53842_1252_1_3781 (ec53842_1252_1_2910 ι ec_h0 C c) (ec53842_1252_1_5744 ι ec_h0 C c)

private theorem ec53842_1252_1_10307 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) ec53842_1252_1_85 ec53842_1252_1_1697 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_826 (ec53842_1252_1_6656 ι ec_h0 C c) ec53842_1252_1_85 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1697 (ec53842_1252_1_7107 ι ec_h0 C c)

private theorem ec53842_1252_1_10368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_576)) (Nat.mul (nat_lit 2) ec53842_1252_1_795) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4884 ec53842_1252_1_576 ec53842_1252_1_795 (nat_lit 2) (ec53842_1252_1_4883 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699)

private theorem ec53842_1252_1_10815 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_558 ι ec_h0)) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ (ec53842_1252_1_5805 ι ec_h0 C c (ec53842_1252_1_558 ι ec_h0) (ec53842_1252_1_5769 ι ec_h0 C c (ec53842_1252_1_870 ι ec_h0) (ec53842_1252_1_2019 C c) (ec53842_1252_1_9539 ι ec_h0 C c))).1

private theorem ec53842_1252_1_10837 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_346 ec53842_1252_1_4299 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8306 ι ec_h0 C c ec53842_1252_1_346 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_4299 (ec53842_1252_1_8316 ι ec_h0 C c)

private theorem ec53842_1252_1_10920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.mul (Nat.succ (nat_lit 1)) ec53842_1252_1_1124) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4884 ec53842_1252_1_1124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_4884 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_697 ec53842_1252_1_4943 (ec53842_1252_1_4869 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_11179 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_30 ec53842_1252_1_1371 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8306 ι ec_h0 C c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10837 ι ec_h0 C c)

private theorem ec53842_1252_1_11554 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 :=
  ec53842_1252_1_845 ec53842_1252_1_4322 ec53842_1252_1_3984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_4884) ec53842_1252_1_8685 (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_4945 ec53842_1252_1_1800 ec53842_1252_1_2653 Bool.true Bool.false ec53842_1252_1_10920 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_4884 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1025 ec53842_1252_1_1018 ec53842_1252_1_10368 ec53842_1252_1_8717 ec53842_1252_1_3890))

private theorem ec53842_1252_1_11659 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) (ec53842_1252_1_794 (ec53842_1252_1_6656 ι ec_h0 C c) ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_7114 ι ec_h0 C c)) (ec53842_1252_1_7118 ι ec_h0 C c ec53842_1252_1_85 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1697 (ec53842_1252_1_7107 ι ec_h0 C c)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_7114 ι ec_h0 C c) ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_7114 ι ec_h0 C c) ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_7114 ι ec_h0 C c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_7114 ι ec_h0 C c)) (ec53842_1252_1_7130 ι ec_h0 C c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_10307 ι ec_h0 C c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_7114 ι ec_h0 C c) ec53842_1252_1_965 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_7114 ι ec_h0 C c) ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_7118 ι ec_h0 C c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_10307 ι ec_h0 C c))) (ec53842_1252_1_7130 ι ec_h0 C c ec53842_1252_1_85 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1697 (ec53842_1252_1_7107 ι ec_h0 C c)) (ec53842_1252_1_5805 ι ec_h0 C c ec53842_1252_1_576 (ec53842_1252_1_5769 ι ec_h0 C c ec53842_1252_1_960 ec53842_1252_1_2835 (ec53842_1252_1_9536 ι ec_h0 C c))).1)))

private theorem ec53842_1252_1_11745 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.1

private theorem ec53842_1252_1_11771 :
    ∀ (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) d ec53842_1252_1_513)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast d) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513)) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add d ec53842_1252_1_513

private theorem ec53842_1252_1_11775 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_345 ι ec_h0

private theorem ec53842_1252_1_11794 :
    ∀ (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) d ec53842_1252_1_503)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast d) (@Nat.cast Real Real.instNatCast ec53842_1252_1_503)) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add d ec53842_1252_1_503

private theorem ec53842_1252_1_11795 :
    ∀ (d : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_239 d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_239 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  fun (d : Nat) ↦ ec53842_1252_1_564 (ec53842_1252_1_239 d)

private theorem ec53842_1252_1_11799 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11745 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11848 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11799 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11918 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (ec53842_1252_1_239 s) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.true (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11941 :
    ∀ (d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) :=
  fun (d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11778 d)).2

private theorem ec53842_1252_1_11943 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11848 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11945 :
    ∀ (d : Nat), @LE.le Real Real.instLE ec53842_1252_1_576 (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_994 (ec53842_1252_1_11873 d)

private theorem ec53842_1252_1_11947 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_11659 ι ec_h0 C c

private theorem ec53842_1252_1_11949 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8302 ι ec_h0 C c

private theorem ec53842_1252_1_11950 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8316 ι ec_h0 C c

private theorem ec53842_1252_1_11956 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5857 ι ec_h0 C c

private theorem ec53842_1252_1_11969 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) n x → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) x :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5847 ι ec_h0 C c

private theorem ec53842_1252_1_12003 :
    ∀ (k d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_11778 d) k)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) k) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_11778 d) k

private theorem ec53842_1252_1_12005 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_5645 ι ec_h0 C c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_5645 ι ec_h0 C c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_5645 ι ec_h0 C c)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5805 ι ec_h0 C c

private theorem ec53842_1252_1_12011 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_5645 ι ec_h0 C c) → @LE.le Real Real.instLE y (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5771 ι ec_h0 C c

private theorem ec53842_1252_1_12013 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_8317 ι ec_h0 C c) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8347 ι ec_h0 C c

private theorem ec53842_1252_1_12017 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_30 ec53842_1252_1_1371 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_11179 ι ec_h0 C c

private theorem ec53842_1252_1_12019 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8315 ι ec_h0 C c

private theorem ec53842_1252_1_12024 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8343 ι ec_h0 C c

private theorem ec53842_1252_1_12033 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5807 ι ec_h0 C c

private theorem ec53842_1252_1_12034 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_346 ec53842_1252_1_4299 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_10837 ι ec_h0 C c

private theorem ec53842_1252_1_12048 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_558 ι ec_h0)) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_10815 ι ec_h0 C c

private theorem ec53842_1252_1_12167 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11873 d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_1812 (ec53842_1252_1_11873 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_12186 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k)

private theorem ec53842_1252_1_12262 :
    ∀ (d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_239 d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_239 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11873 d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_11795 d (ec53842_1252_1_11873 d)

private theorem ec53842_1252_1_12300 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11842 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_11842 k)).2.1

private theorem ec53842_1252_1_12335 :
    ∀ (k d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LE.le Real Real.instLE (ec53842_1252_1_11873 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast k) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (k d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true (ec53842_1252_1_11873 d) k).2

private theorem ec53842_1252_1_12356 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12130 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_587 (ec53842_1252_1_12130 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12362 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12130 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12130 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12385 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11998 k d)) (@Nat.cast Real Real.instNatCast s) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_1252_1_11998 k d) s hs

private theorem ec53842_1252_1_12387 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12335 k d).1

private theorem ec53842_1252_1_12405 :
    ∀ (d : Nat), @LE.le Real Real.instLE ec53842_1252_1_859 (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12212 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1321 (ec53842_1252_1_12212 d) ec53842_1252_1_1806

private theorem ec53842_1252_1_12427 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12212 d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12212 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_1799 (ec53842_1252_1_12212 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_12473 :
    ∀ (k d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12335 k d).2.1

private theorem ec53842_1252_1_12479 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1181 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1635 (ec53842_1252_1_12431 d)

private theorem ec53842_1252_1_12482 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1181 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1556 (ec53842_1252_1_12431 d)

private theorem ec53842_1252_1_12483 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12404 d)

private theorem ec53842_1252_1_12499 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1475 (ec53842_1252_1_12431 d)

private theorem ec53842_1252_1_12511 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12404 d)

private theorem ec53842_1252_1_12519 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12404 d)

private theorem ec53842_1252_1_12525 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) ec53842_1252_1_744 (ec53842_1252_1_12404 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12404 d)

private theorem ec53842_1252_1_12560 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1472 (ec53842_1252_1_12431 d)

private theorem ec53842_1252_1_12586 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1050 (ec53842_1252_1_12549 d)

private theorem ec53842_1252_1_12589 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1096 (ec53842_1252_1_12549 d)

private theorem ec53842_1252_1_12601 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d) ec53842_1252_1_647 (ec53842_1252_1_12549 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1112 (ec53842_1252_1_12549 d)

private theorem ec53842_1252_1_12611 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12561 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12561 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12561 d)

private theorem ec53842_1252_1_12615 :
    ∀ (k d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))))))))))))) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)

private theorem ec53842_1252_1_12622 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12561 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12561 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12561 d)

private theorem ec53842_1252_1_12627 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12491 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12491 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12491 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12491 d)

private theorem ec53842_1252_1_12629 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12561 d) ec53842_1252_1_744 (ec53842_1252_1_12561 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12561 d)

private theorem ec53842_1252_1_12641 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12564 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12564 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12564 d)

private theorem ec53842_1252_1_12643 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1173 (ec53842_1252_1_12549 d)

private theorem ec53842_1252_1_12657 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12491 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12491 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12491 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12491 d)

private theorem ec53842_1252_1_12660 :
    ∀ (k d s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) → @LE.le Real Real.instLE (ec53842_1252_1_12077 k d) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_12673 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12491 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12491 d)

private theorem ec53842_1252_1_12678 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12564 d)

private theorem ec53842_1252_1_12684 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12561 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12561 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12561 d)

private theorem ec53842_1252_1_12690 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11887 d) (ec53842_1252_1_11790 ι ec_h0))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11790 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11887 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true (ec53842_1252_1_11887 d) (ec53842_1252_1_11790 ι ec_h0)).2.2.1

private theorem ec53842_1252_1_12691 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12615 k d).1

private theorem ec53842_1252_1_12692 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_12546 ι ec_h0 C c d)).1

private theorem ec53842_1252_1_12694 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12602 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12602 d)

private theorem ec53842_1252_1_12715 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1704 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12716 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) d t :=
  fun (k : Nat) ↦ ec53842_1252_1_1758 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12717 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1221 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1590 (ec53842_1252_1_12593 d)

private theorem ec53842_1252_1_12770 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1665 (ec53842_1252_1_12593 d)

private theorem ec53842_1252_1_12772 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1066 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1530 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12781 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1221 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1414 (ec53842_1252_1_12593 d)

private theorem ec53842_1252_1_12787 :
    ∀ (k d : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12481 k d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12481 k d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12481 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 5) y) :=
  fun (k d : Nat) ↦ ec53842_1252_1_520 (nat_lit 5) (ec53842_1252_1_12481 k d)

private theorem ec53842_1252_1_12790 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1066 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1675 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12793 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1439 (ec53842_1252_1_12593 d)

private theorem ec53842_1252_1_12794 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12602 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12602 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12602 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12602 d)

private theorem ec53842_1252_1_12817 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12736 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12736 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12736 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12736 d)

private theorem ec53842_1252_1_12820 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12736 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12736 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12736 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12736 d)

private theorem ec53842_1252_1_12829 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) ec53842_1252_1_744 (ec53842_1252_1_12807 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12807 d)

private theorem ec53842_1252_1_12839 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12807 d)

private theorem ec53842_1252_1_12843 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12861 :
    ∀ (k d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12481 k d) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12481 k d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12481 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_12481 k d)).2.1

private theorem ec53842_1252_1_12864 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12869 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12870 :
    ∀ (k d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))))))))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12615 k d).2.2.2.2

private theorem ec53842_1252_1_12877 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12807 d)

private theorem ec53842_1252_1_12879 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add k_1 l) Bool.false :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12888 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12807 d)

private theorem ec53842_1252_1_12897 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12848 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12848 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12848 d)

private theorem ec53842_1252_1_12967 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12848 d)

private theorem ec53842_1252_1_12970 :
    ∀ (d : Nat) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) ec53842_1252_1_3405 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) ec53842_1252_1_5411 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add ec53842_1252_1_3405 ec53842_1252_1_5411) (Bool.or Bool.false t) :=
  fun (d : Nat) ↦ ec53842_1252_1_12678 d ec53842_1252_1_3405 ec53842_1252_1_5411 Bool.false

private theorem ec53842_1252_1_12977 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12848 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12848 d)

private theorem ec53842_1252_1_12979 :
    ∀ (d : Nat) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) ec53842_1252_1_2224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) ec53842_1252_1_7158 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add ec53842_1252_1_2224 ec53842_1252_1_7158) (Bool.or Bool.false t) :=
  fun (d : Nat) ↦ ec53842_1252_1_12678 d ec53842_1252_1_2224 ec53842_1252_1_7158 Bool.false

private theorem ec53842_1252_1_12981 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12848 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12848 d)

private theorem ec53842_1252_1_12995 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11760 ι ec_h0) → @LE.le Real Real.instLE (ec53842_1252_1_12129 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11760 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12129 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11760 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12129 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11760 ι ec_h0) → @LE.le Real Real.instLE (ec53842_1252_1_11760 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12129 d) → @LE.le Real Real.instLE (ec53842_1252_1_12129 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11760 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12129 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11760 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12129 d))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)).2.2.2.2.2

private theorem ec53842_1252_1_13003 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12116 k d) → @LE.le Real Real.instLE (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d)

private theorem ec53842_1252_1_13037 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_802 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1245 (ec53842_1252_1_12933 k)

private theorem ec53842_1252_1_13045 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k) d t :=
  fun (k : Nat) ↦ ec53842_1252_1_1259 (ec53842_1252_1_12933 k)

private theorem ec53842_1252_1_13052 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k) ec53842_1252_1_802 (ec53842_1252_1_12933 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1153 (ec53842_1252_1_12933 k)

private theorem ec53842_1252_1_13085 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_802 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1257 (ec53842_1252_1_12933 k)

private theorem ec53842_1252_1_13145 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13071 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13071 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13071 k)

private theorem ec53842_1252_1_13154 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13071 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13071 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13071 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13071 k)

private theorem ec53842_1252_1_13182 :
    ∀ (k d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12870 k d).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules k).1

private theorem ec53842_1252_1_13188 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12870 k d).2.2.2.2.2.2.1

private theorem ec53842_1252_1_13227 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_3864 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_2343 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_3864 ec53842_1252_1_2343) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_12864 k ec53842_1252_1_3864 ec53842_1252_1_2343 Bool.true Bool.true

private theorem ec53842_1252_1_13276 :
    ∀ (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13071 k) ec53842_1252_1_576 ec53842_1252_1_1014 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13071 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1014) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13071 k) ec53842_1252_1_576 ec53842_1252_1_1014

private theorem ec53842_1252_1_13319 :
    ∀ (k d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_12077 k d) (ec53842_1252_1_12116 k d) (ec53842_1252_1_12003 k d)

private theorem ec53842_1252_1_13329 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12077 k d) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.true (ec53842_1252_1_12077 k d) (ec53842_1252_1_239 s) (ec53842_1252_1_12385 k d s hs)

private theorem ec53842_1252_1_13331 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12400 k) ec53842_1252_1_3983) → @LT.lt Real Real.instLT ec53842_1252_1_3983 (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945) (ec53842_1252_1_12400 k) ec53842_1252_1_3983

private theorem ec53842_1252_1_13404 :
    ∀ (k d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12116 k d)) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_12077 k d) (ec53842_1252_1_12116 k d) (ec53842_1252_1_12003 k d)

private theorem ec53842_1252_1_13441 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850048) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850048) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850048) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_371 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d)

private theorem ec53842_1252_1_13466 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d)

private theorem ec53842_1252_1_13474 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_13476 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850048) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850048) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850048) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_371 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d)

private theorem ec53842_1252_1_13519 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13421 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13421 ι ec_h0 d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13421 ι ec_h0 d) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13421 ι ec_h0 d)

private theorem ec53842_1252_1_13540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13420 ι ec_h0 C c d)) ec53842_1252_1_354) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354

private theorem ec53842_1252_1_13555 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_627 (ec53842_1252_1_13535 ι ec_h0 C c d)

private theorem ec53842_1252_1_13650 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12440 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12355 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_12440 ι ec_h0 d) (ec53842_1252_1_12355 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_11754 d) (ec53842_1252_1_11790 ι ec_h0))

private theorem ec53842_1252_1_13687 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_5896 ι ec_h0 C c (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_5896 ι ec_h0 C c (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c) k (ec53842_1252_1_11943 ι ec_h0 C c S k genericMarker).2)

private theorem ec53842_1252_1_13710 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12212 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1181 ec53842_1252_1_647) :=
  fun (d : Nat) ↦ ec53842_1252_1_12482 d ec53842_1252_1_647 (ec53842_1252_1_12212 d) ec53842_1252_1_5596 (ec53842_1252_1_12560 d)

private theorem ec53842_1252_1_13720 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) ec53842_1252_1_519 ec53842_1252_1_4563 :=
  fun (d : Nat) ↦ ec53842_1252_1_12511 d ec53842_1252_1_519 (ec53842_1252_1_12212 d) ec53842_1252_1_4563 (ec53842_1252_1_12525 d)

private theorem ec53842_1252_1_13734 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) ec53842_1252_1_647 ec53842_1252_1_5596 :=
  fun (d : Nat) ↦ ec53842_1252_1_12499 d ec53842_1252_1_647 (ec53842_1252_1_12212 d) ec53842_1252_1_5596 (ec53842_1252_1_12560 d)

private theorem ec53842_1252_1_13753 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) (ec53842_1252_1_12212 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1181 ec53842_1252_1_647) :=
  fun (d : Nat) ↦ ec53842_1252_1_12479 d ec53842_1252_1_647 (ec53842_1252_1_12212 d) ec53842_1252_1_5596 (ec53842_1252_1_12560 d)

private theorem ec53842_1252_1_13794 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13535 ι ec_h0 C c d)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.true (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_13799 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1533 d_1) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d)

private theorem ec53842_1252_1_13815 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1533 d_1) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d)

private theorem ec53842_1252_1_13817 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) d_1 t :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d)

private theorem ec53842_1252_1_13821 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d)

private theorem ec53842_1252_1_13831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_595 (ec53842_1252_1_12669 ι ec_h0 d) (@Fintype.card_pos (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (ec53842_1252_1_12227 ι ec_h0 d) (@instNonemptyOfInhabited (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instInhabited ι d)))

private theorem ec53842_1252_1_13836 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_13831 ι ec_h0 d).1

private theorem ec53842_1252_1_13838 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13535 ι ec_h0 C c d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (ec53842_1252_1_13794 ι ec_h0 C c d).2.1

private theorem ec53842_1252_1_13844 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12561 d) ec53842_1252_1_519 (ec53842_1252_1_12171 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12684 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12171 d) (ec53842_1252_1_12629 d)

private theorem ec53842_1252_1_13854 :
    ∀ (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13802 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13802 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13802 d)

private theorem ec53842_1252_1_13862 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13802 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13802 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13802 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13802 d)

private theorem ec53842_1252_1_13865 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13802 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13802 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13802 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13802 d)

private theorem ec53842_1252_1_13878 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d) ec53842_1252_1_464 (ec53842_1252_1_12191 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12643 d ec53842_1252_1_464 (ec53842_1252_1_239 d) (ec53842_1252_1_12191 d) (ec53842_1252_1_12601 d)

private theorem ec53842_1252_1_13888 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d)) (ec53842_1252_1_239 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 ec53842_1252_1_464) :=
  fun (d : Nat) ↦ ec53842_1252_1_12589 d ec53842_1252_1_464 (ec53842_1252_1_239 d) (ec53842_1252_1_12191 d) (ec53842_1252_1_12601 d)

private theorem ec53842_1252_1_13890 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099298156548) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_818 d_1) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)

private theorem ec53842_1252_1_13891 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099298156548) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_818 d_1) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)

private theorem ec53842_1252_1_13892 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)

private theorem ec53842_1252_1_13902 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099298156548) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) d_1 t :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)

private theorem ec53842_1252_1_13912 :
    ∀ (k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13895 k d) (Nat.add k_1 l) Bool.true :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13895 k d)

private theorem ec53842_1252_1_13914 :
    ∀ (k d : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13895 k d)

private theorem ec53842_1252_1_13944 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) ec53842_1252_1_769 (ec53842_1252_1_12315 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12793 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12315 d) (ec53842_1252_1_12770 d)

private theorem ec53842_1252_1_13948 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_698 ec53842_1252_1_5611 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k)

private theorem ec53842_1252_1_13951 :
    ∀ (k d n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) ec53842_1252_1_576 ec53842_1252_1_1063 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1063) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13895 k d) ec53842_1252_1_576 ec53842_1252_1_1063

private theorem ec53842_1252_1_13977 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12033 ι ec_h0 C c (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_13687 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14038 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) (ec53842_1252_1_239 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_519) :=
  fun (d : Nat) ↦ ec53842_1252_1_12839 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12437 d) (ec53842_1252_1_12829 d)

private theorem ec53842_1252_1_14067 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) ec53842_1252_1_519 (ec53842_1252_1_12437 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12888 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12437 d) (ec53842_1252_1_12829 d)

private theorem ec53842_1252_1_14092 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) d_1 t :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d)

private theorem ec53842_1252_1_14099 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d)

private theorem ec53842_1252_1_14111 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1234 d_1) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d)

private theorem ec53842_1252_1_14114 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1234 d_1) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d)

private theorem ec53842_1252_1_14122 :
    ∀ (k d k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14082 k d) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14082 k d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14082 k d) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_14082 k d)

private theorem ec53842_1252_1_14137 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) ec53842_1252_1_62 ec53842_1252_1_2058 :=
  fun (d : Nat) ↦ ec53842_1252_1_12511 d ec53842_1252_1_62 ec53842_1252_1_2752 ec53842_1252_1_2058 (ec53842_1252_1_13720 d)

private theorem ec53842_1252_1_14146 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) ec53842_1252_1_464 ec53842_1252_1_3104 :=
  fun (d : Nat) ↦ ec53842_1252_1_12499 d ec53842_1252_1_464 ec53842_1252_1_2752 ec53842_1252_1_3104 (ec53842_1252_1_13734 d)

private theorem ec53842_1252_1_14207 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k) ec53842_1252_1_404 (ec53842_1252_1_12084 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13045 k ec53842_1252_1_404 (ec53842_1252_1_12130 k) (ec53842_1252_1_12084 k) (ec53842_1252_1_13052 k)

private theorem ec53842_1252_1_14214 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12705 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1315 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_4053 (ec53842_1252_1_13836 ι ec_h0 d)

private theorem ec53842_1252_1_14244 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12033 ι ec_h0 C c (nat_lit 1) (ec53842_1252_1_11842 k) (ec53842_1252_1_13977 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14249 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) (ec53842_1252_1_11842 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11969 ι ec_h0 C c (nat_lit 2) (ec53842_1252_1_11842 k) (ec53842_1252_1_13977 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14275 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12561 d) ec53842_1252_1_62 ec53842_1252_1_1971 :=
  fun (d : Nat) ↦ ec53842_1252_1_12684 d ec53842_1252_1_62 (ec53842_1252_1_11887 d) ec53842_1252_1_1971 (ec53842_1252_1_13844 d)

private theorem ec53842_1252_1_14284 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_12549 d) ec53842_1252_1_69 ec53842_1252_1_2062 :=
  fun (d : Nat) ↦ ec53842_1252_1_12643 d ec53842_1252_1_69 (ec53842_1252_1_11887 d) ec53842_1252_1_2062 (ec53842_1252_1_13878 d)

private theorem ec53842_1252_1_14317 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1209 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)

private theorem ec53842_1252_1_14324 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)

private theorem ec53842_1252_1_14328 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_493 ec53842_1252_1_3128 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)

private theorem ec53842_1252_1_14330 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)

private theorem ec53842_1252_1_14342 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1209 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)

private theorem ec53842_1252_1_14353 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_14326 ι ec_h0 C c d)

private theorem ec53842_1252_1_14359 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) (Nat.mul (Nat.succ n) k) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_14326 ι ec_h0 C c d)

private theorem ec53842_1252_1_14364 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_14326 ι ec_h0 C c d)

private theorem ec53842_1252_1_14372 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_14326 ι ec_h0 C c d)

private theorem ec53842_1252_1_14373 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_14326 ι ec_h0 C c d)

private theorem ec53842_1252_1_14407 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_14371 ι ec_h0 C c d)

private theorem ec53842_1252_1_14414 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_14371 ι ec_h0 C c d)

private theorem ec53842_1252_1_14421 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_14371 ι ec_h0 C c d)

private theorem ec53842_1252_1_14426 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_14371 ι ec_h0 C c d)

private theorem ec53842_1252_1_14444 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14419 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14419 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14419 ι ec_h0 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_14419 ι ec_h0 C c d)

private theorem ec53842_1252_1_14449 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14419 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_14419 ι ec_h0 C c d)

private theorem ec53842_1252_1_14462 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) ec53842_1252_1_69 ec53842_1252_1_1555 :=
  fun (d : Nat) ↦ ec53842_1252_1_12499 d ec53842_1252_1_69 ec53842_1252_1_859 ec53842_1252_1_1555 (ec53842_1252_1_14146 d)

private theorem ec53842_1252_1_14465 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)

private theorem ec53842_1252_1_14468 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_731 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)

private theorem ec53842_1252_1_14469 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_731 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)

private theorem ec53842_1252_1_14470 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)

private theorem ec53842_1252_1_14478 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14457 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14457 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_14457 ι ec_h0 C c d)

private theorem ec53842_1252_1_14481 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) ec53842_1252_1_387 (ec53842_1252_1_12071 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12793 d ec53842_1252_1_387 ec53842_1252_1_2622 (ec53842_1252_1_12071 d) (ec53842_1252_1_13944 d)

private theorem ec53842_1252_1_14566 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) ec53842_1252_1_39 ec53842_1252_1_1627 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) ec53842_1252_1_39 (ec53842_1252_1_12982 ι ec_h0 d) ec53842_1252_1_1627 (ec53842_1252_1_13466 ι ec_h0 d)

private theorem ec53842_1252_1_14593 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) ec53842_1252_1_62 (ec53842_1252_1_12270 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12888 d ec53842_1252_1_62 ec53842_1252_1_2622 (ec53842_1252_1_12270 d) (ec53842_1252_1_14067 d)

private theorem ec53842_1252_1_14608 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_62) :=
  fun (d : Nat) ↦ ec53842_1252_1_12839 d ec53842_1252_1_62 ec53842_1252_1_2622 (ec53842_1252_1_12270 d) (ec53842_1252_1_14067 d)

private theorem ec53842_1252_1_14626 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099293700140) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099293700140) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d)

private theorem ec53842_1252_1_14627 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099293700140) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099293700140) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_767 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d)

private theorem ec53842_1252_1_14638 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d)

private theorem ec53842_1252_1_14647 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099293700140) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099293700140) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_767 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d)

private theorem ec53842_1252_1_14662 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14629 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14629 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_14629 ι ec_h0 C c d)

private theorem ec53842_1252_1_14674 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14629 ι ec_h0 C c d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14629 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_14629 ι ec_h0 C c d)

private theorem ec53842_1252_1_14681 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_144 ec53842_1252_1_1547 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)

private theorem ec53842_1252_1_14692 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k) ec53842_1252_1_231 ec53842_1252_1_1415 :=
  fun (k : Nat) ↦ ec53842_1252_1_13045 k ec53842_1252_1_231 (ec53842_1252_1_11842 k) ec53842_1252_1_1415 (ec53842_1252_1_14207 k)

private theorem ec53842_1252_1_14717 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1181 (nat_lit 1)) :=
  fun (d : Nat) ↦ ec53842_1252_1_12479 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_14462 d)

private theorem ec53842_1252_1_14764 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) ec53842_1252_1_150 ec53842_1252_1_1392 :=
  fun (d : Nat) ↦ ec53842_1252_1_12793 d ec53842_1252_1_150 (ec53842_1252_1_11873 d) ec53842_1252_1_1392 (ec53842_1252_1_14481 d)

private theorem ec53842_1252_1_14780 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) (ec53842_1252_1_12400 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11969 ι ec_h0 C c (nat_lit 0) (ec53842_1252_1_12400 k) (ec53842_1252_1_12033 ι ec_h0 C c (nat_lit 0) (ec53842_1252_1_12130 k) (ec53842_1252_1_14244 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14810 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12300 k (ec53842_1252_1_12186 k (ec53842_1252_1_11956 ι ec_h0 C c (ec53842_1252_1_11842 k) (ec53842_1252_1_11947 ι ec_h0 C c) (ec53842_1252_1_14249 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_14814 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13580 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13613 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_13580 ι ec_h0 C c d) (ec53842_1252_1_13613 ι ec_h0 C c d) (ec53842_1252_1_13540 ι ec_h0 C c d)

private theorem ec53842_1252_1_14833 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12130 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11956 ι ec_h0 C c (ec53842_1252_1_12130 k) (ec53842_1252_1_11947 ι ec_h0 C c) (ec53842_1252_1_11969 ι ec_h0 C c (nat_lit 1) (ec53842_1252_1_12130 k) (ec53842_1252_1_14244 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14912 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add (nat_lit 0) ec53842_1252_1_2055) Bool.false :=
  fun (d : Nat) ↦ ec53842_1252_1_12641 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_2055 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12564 d)) (ec53842_1252_1_12479 d ec53842_1252_1_69 ec53842_1252_1_859 ec53842_1252_1_1555 (ec53842_1252_1_14146 d)) ec53842_1252_1_1806

private theorem ec53842_1252_1_14913 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11873 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 (nat_lit 1)) :=
  fun (d : Nat) ↦ ec53842_1252_1_12877 d (nat_lit 1) (ec53842_1252_1_11873 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14593 d)

private theorem ec53842_1252_1_14915 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1066 (nat_lit 1)) :=
  fun (k : Nat) ↦ ec53842_1252_1_12790 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872)) (ec53842_1252_1_14681 k)

private theorem ec53842_1252_1_14955 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec53842_1252_1_802 (ec53842_1252_1_12933 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_802 (nat_lit 1)) :=
  fun (k : Nat) ↦ ec53842_1252_1_13037 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec53842_1252_1_14692 k)

private theorem ec53842_1252_1_14983 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d)) (ec53842_1252_1_12212 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1533 ec53842_1252_1_1033) :=
  fun (d : Nat) ↦ ec53842_1252_1_13799 d ec53842_1252_1_1033 (ec53842_1252_1_12212 d) (ec53842_1252_1_13317 d) (ec53842_1252_1_13821 d)

private theorem ec53842_1252_1_14992 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) ec53842_1252_1_1033 (ec53842_1252_1_13317 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_13817 d ec53842_1252_1_1033 (ec53842_1252_1_12212 d) (ec53842_1252_1_13317 d) (ec53842_1252_1_13821 d)

private theorem ec53842_1252_1_15065 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12440 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.true (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_12440 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_12255 ι ec_h0 d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.card_le ι ec_h0 d)) (ec53842_1252_1_14214 ι ec_h0 d)

private theorem ec53842_1252_1_15066 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) ec53842_1252_1_443 (ec53842_1252_1_12950 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13902 k d ec53842_1252_1_443 (ec53842_1252_1_12769 k d) (ec53842_1252_1_12950 k d) (ec53842_1252_1_13892 k d)

private theorem ec53842_1252_1_15166 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3034 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15169 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15171 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15172 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3034 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15174 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15175 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15176 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15177 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15178 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add k_1 l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15179 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15180 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.mul (Nat.succ n) k_1) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15181 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15188 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) ec53842_1252_1_2752 ec53842_1252_1_3825 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2752) (Nat.mul n ec53842_1252_1_3825) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15176 ι ec_h0 C c k d ec53842_1252_1_2752 ec53842_1252_1_3825

private theorem ec53842_1252_1_15233 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) ec53842_1252_1_700 (ec53842_1252_1_13568 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_14092 k d ec53842_1252_1_700 (ec53842_1252_1_12446 d) (ec53842_1252_1_13568 k d) (ec53842_1252_1_14099 k d)

private theorem ec53842_1252_1_15278 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12564 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_859 ec53842_1252_1_3021)) (Nat.add ec53842_1252_1_1931 ec53842_1252_1_2410) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12564 d) ec53842_1252_1_859 ec53842_1252_1_3021 ec53842_1252_1_1931 ec53842_1252_1_2410 (ec53842_1252_1_12482 d ec53842_1252_1_69 ec53842_1252_1_859 ec53842_1252_1_1555 (ec53842_1252_1_14146 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12564 d) ec53842_1252_1_2752 ec53842_1252_1_2334 (nat_lit 1) (ec53842_1252_1_12482 d ec53842_1252_1_464 ec53842_1252_1_2752 ec53842_1252_1_3104 (ec53842_1252_1_13734 d)))

private theorem ec53842_1252_1_15280 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add ec53842_1252_1_1747 ec53842_1252_1_2223) Bool.false :=
  fun (d : Nat) ↦ ec53842_1252_1_12641 d ec53842_1252_1_576 ec53842_1252_1_2752 ec53842_1252_1_1747 ec53842_1252_1_2223 (ec53842_1252_1_12482 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_14462 d)) (ec53842_1252_1_12479 d ec53842_1252_1_464 ec53842_1252_1_2752 ec53842_1252_1_3104 (ec53842_1252_1_13734 d)) ec53842_1252_1_6167

private theorem ec53842_1252_1_15290 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.mul (Nat.succ (nat_lit 2097087)) ec53842_1252_1_2080) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12869 k ec53842_1252_1_2080 Bool.true (nat_lit 2097087) (ec53842_1252_1_12843 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12785 k)) (ec53842_1252_1_14915 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_15308 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) ec53842_1252_1_167 ec53842_1252_1_1476 :=
  fun (k d : Nat) ↦ ec53842_1252_1_13902 k d ec53842_1252_1_167 (ec53842_1252_1_12481 k d) ec53842_1252_1_1476 (ec53842_1252_1_15066 k d)

private theorem ec53842_1252_1_15311 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) ec53842_1252_1_731 (ec53842_1252_1_13200 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_13817 d ec53842_1252_1_731 ec53842_1252_1_2752 (ec53842_1252_1_13200 d) (ec53842_1252_1_14992 d)

private theorem ec53842_1252_1_15332 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_686 (ec53842_1252_1_13788 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14330 ι ec_h0 C c d ec53842_1252_1_686 (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_13788 ι ec_h0 C c d) (ec53842_1252_1_14324 ι ec_h0 C c d)

private theorem ec53842_1252_1_15392 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_13656 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14407 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_13656 ι ec_h0 C c d) (ec53842_1252_1_14414 ι ec_h0 C c d)

private theorem ec53842_1252_1_15403 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_2041 ec53842_1252_1_2530) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12843 k ec53842_1252_1_914 (ec53842_1252_1_12400 k) ec53842_1252_1_2041 ec53842_1252_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_576 ec53842_1252_1_1752 (nat_lit 2097152) (ec53842_1252_1_12772 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872)) (ec53842_1252_1_14681 k))) (ec53842_1252_1_12790 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k))

private theorem ec53842_1252_1_15407 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)) (ec53842_1252_1_13535 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_731 ec53842_1252_1_468) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14468 ι ec_h0 C c d ec53842_1252_1_468 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_13675 ι ec_h0 C c d) (ec53842_1252_1_14465 ι ec_h0 C c d)

private theorem ec53842_1252_1_15409 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) ec53842_1252_1_468 (ec53842_1252_1_13675 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14470 ι ec_h0 C c d ec53842_1252_1_468 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_13675 ι ec_h0 C c d) (ec53842_1252_1_14465 ι ec_h0 C c d)

private theorem ec53842_1252_1_15439 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) ec53842_1252_1_485 (ec53842_1252_1_12388 k) :=
  fun (k d : Nat) ↦ ec53842_1252_1_14092 k d ec53842_1252_1_485 (ec53842_1252_1_12769 k d) (ec53842_1252_1_12388 k) (ec53842_1252_1_15233 k d)

private theorem ec53842_1252_1_15442 :
    ∀ (k d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_818 (nat_lit 1)) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13891 k d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350099298156548)) (ec53842_1252_1_15308 k d)

private theorem ec53842_1252_1_15465 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) ec53842_1252_1_360 (ec53842_1252_1_13849 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14626 ι ec_h0 C c d ec53842_1252_1_360 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_13849 ι ec_h0 C c d) (ec53842_1252_1_14638 ι ec_h0 C c d)

private theorem ec53842_1252_1_15472 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) ec53842_1252_1_468 (ec53842_1252_1_13008 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_13817 d ec53842_1252_1_468 ec53842_1252_1_859 (ec53842_1252_1_13008 d) (ec53842_1252_1_15311 d)

private theorem ec53842_1252_1_15599 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) ec53842_1252_1_7957 Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3983 (ec53842_1252_1_12400 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1592 (ec53842_1252_1_12607 k) ec53842_1252_1_7957 ec53842_1252_1_3983 (ec53842_1252_1_12400 k) ec53842_1252_1_3957 ec53842_1252_1_2484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_859 ec53842_1252_1_3056 ec53842_1252_1_1967 ec53842_1252_1_2517 (ec53842_1252_1_12790 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_2752 ec53842_1252_1_2168 (nat_lit 64) (ec53842_1252_1_12790 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)))) (ec53842_1252_1_12772 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15606 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) ec53842_1252_1_166 ec53842_1252_1_1579 :=
  fun (k d : Nat) ↦ ec53842_1252_1_14092 k d ec53842_1252_1_166 (ec53842_1252_1_11842 k) ec53842_1252_1_1579 (ec53842_1252_1_15439 k d)

private theorem ec53842_1252_1_15612 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_471 ec53842_1252_1_4433 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14330 ι ec_h0 C c d ec53842_1252_1_471 (ec53842_1252_1_13602 ι ec_h0 C c d) ec53842_1252_1_4433 (ec53842_1252_1_15332 ι ec_h0 C c d)

private theorem ec53842_1252_1_15634 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) (Nat.add ec53842_1252_1_3267 ec53842_1252_1_1146) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12848 d) (ec53842_1252_1_11880 d) (ec53842_1252_1_11873 d) ec53842_1252_1_3267 ec53842_1252_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12848 d) (ec53842_1252_1_239 d) ec53842_1252_1_2622 ec53842_1252_1_1832 ec53842_1252_1_1565 (ec53842_1252_1_12877 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12437 d) (ec53842_1252_1_12829 d)) (ec53842_1252_1_12877 d ec53842_1252_1_62 ec53842_1252_1_2622 (ec53842_1252_1_12270 d) (ec53842_1252_1_14067 d))) (ec53842_1252_1_12839 d (nat_lit 1) (ec53842_1252_1_11873 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14593 d)) (ec53842_1252_1_11771 d)

private theorem ec53842_1252_1_15650 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) ec53842_1252_1_159 (ec53842_1252_1_12242 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_13817 d ec53842_1252_1_159 (ec53842_1252_1_12129 d) (ec53842_1252_1_12242 d) (ec53842_1252_1_15472 d)

private theorem ec53842_1252_1_15654 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_12988 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14407 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15392 ι ec_h0 C c d)

private theorem ec53842_1252_1_15685 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) ec53842_1252_1_159 (ec53842_1252_1_12948 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14470 ι ec_h0 C c d ec53842_1252_1_159 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_12948 ι ec_h0 C c d) (ec53842_1252_1_15409 ι ec_h0 C c d)

private theorem ec53842_1252_1_15688 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4402 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15689 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15690 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15691 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4402 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15693 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15695 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15696 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15698 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15701 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15702 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15703 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15704 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15705 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15706 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15787 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_94 ec53842_1252_1_1409 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14330 ι ec_h0 C c d ec53842_1252_1_94 ec53842_1252_1_2752 ec53842_1252_1_1409 (ec53842_1252_1_15612 ι ec_h0 C c d)

private theorem ec53842_1252_1_15794 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) ec53842_1252_1_110 ec53842_1252_1_1661 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14626 ι ec_h0 C c d ec53842_1252_1_110 (ec53842_1252_1_13674 ι ec_h0 C c d) ec53842_1252_1_1661 (ec53842_1252_1_15465 ι ec_h0 C c d)

private theorem ec53842_1252_1_15865 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_5327 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_5177 ec53842_1252_1_5327) (Bool.or Bool.false Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_12864 k ec53842_1252_1_5177 ec53842_1252_1_5327 Bool.false Bool.true (ec53842_1252_1_12864 k ec53842_1252_1_2221 ec53842_1252_1_3763 Bool.false Bool.false (ec53842_1252_1_12879 k ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1923 (nat_lit 0) (ec53842_1252_1_12772 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12785 k)) ec53842_1252_1_1813) (ec53842_1252_1_12869 k ec53842_1252_1_3538 Bool.false (nat_lit 63) (ec53842_1252_1_12879 k ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_2183 ec53842_1252_1_1484 (ec53842_1252_1_12772 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)) (ec53842_1252_1_14915 k) ec53842_1252_1_6147)))

private theorem ec53842_1252_1_15876 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_2800 (ec53842_1252_1_14987 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_2800 (ec53842_1252_1_12446 d) (ec53842_1252_1_14987 ι ec_h0 C c k d) (ec53842_1252_1_15171 ι ec_h0 C c k d)

private theorem ec53842_1252_1_15928 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1209 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14317 ι ec_h0 C c d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850108)) (ec53842_1252_1_15787 ι ec_h0 C c d)

private theorem ec53842_1252_1_16072 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11887 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_12561 d) ec53842_1252_1_6330 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11887 d) (nat_lit 0) ec53842_1252_1_1565 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12602 d)) (ec53842_1252_1_12611 d ec53842_1252_1_62 (ec53842_1252_1_11887 d) ec53842_1252_1_1971 (ec53842_1252_1_13844 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_12794 d ec53842_1252_1_2229 ec53842_1252_1_5292 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12602 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 d) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_12694 d) (ec53842_1252_1_12622 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12171 d) (ec53842_1252_1_12629 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec53842_1252_1_12794 d ec53842_1252_1_1546 ec53842_1252_1_4315 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12602 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_927 (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_12694 d) (ec53842_1252_1_12622 d (nat_lit 1) ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14275 d)) ec53842_1252_1_5891) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12602 d) (ec53842_1252_1_11922 d) (ec53842_1252_1_11887 d) ec53842_1252_1_3065 ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12602 d) (ec53842_1252_1_239 d) ec53842_1252_1_927 ec53842_1252_1_1832 ec53842_1252_1_1097 (ec53842_1252_1_12611 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12171 d) (ec53842_1252_1_12629 d)) (ec53842_1252_1_12611 d (nat_lit 1) ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14275 d))) (ec53842_1252_1_12622 d ec53842_1252_1_62 (ec53842_1252_1_11887 d) ec53842_1252_1_1971 (ec53842_1252_1_13844 d)) (ec53842_1252_1_11794 d))))

private theorem ec53842_1252_1_16095 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_2631 (ec53842_1252_1_14748 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_2631 (ec53842_1252_1_12769 k d) (ec53842_1252_1_14748 ι ec_h0 C c k d) (ec53842_1252_1_15876 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16129 :
    ∀ (d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_239 d) (ec53842_1252_1_11873 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1282 (ec53842_1252_1_12807 d) ec53842_1252_1_5385 (ec53842_1252_1_239 d) (ec53842_1252_1_11873 d) ec53842_1252_1_2012 ec53842_1252_1_1097 (ec53842_1252_1_14038 d) (ec53842_1252_1_14913 d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_12967 d ec53842_1252_1_4255 ec53842_1252_1_1932 Bool.false Bool.false (ec53842_1252_1_15634 d) (ec53842_1252_1_12897 d ec53842_1252_1_2729 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1732 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_12848 d) ec53842_1252_1_2622 ec53842_1252_1_1732 (ec53842_1252_1_14608 d)) (ec53842_1252_1_12981 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 (Nat.add ec53842_1252_1_2653 ec53842_1252_1_1800) ec53842_1252_1_2729 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1298 (nat_lit 0) ec53842_1252_1_8685 ec53842_1252_1_4943 (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_1252_1_4945 ec53842_1252_1_2653 ec53842_1252_1_1800 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_4884 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1025 ec53842_1252_1_1018 ec53842_1252_1_10368 ec53842_1252_1_8717 ec53842_1252_1_6107) ec53842_1252_1_10920))))

private theorem ec53842_1252_1_16136 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11873 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_12807 d) ec53842_1252_1_6471 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11873 d) (nat_lit 0) ec53842_1252_1_1097 (ec53842_1252_1_12981 d) (ec53842_1252_1_14913 d) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_12967 d ec53842_1252_1_2229 ec53842_1252_1_5350 Bool.false Bool.true (ec53842_1252_1_12897 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 d) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_12977 d) (ec53842_1252_1_14038 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec53842_1252_1_12967 d ec53842_1252_1_1970 ec53842_1252_1_4255 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12848 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_12977 d) (ec53842_1252_1_14608 d) ec53842_1252_1_11554) (ec53842_1252_1_15634 d)))

private theorem ec53842_1252_1_16162 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13003 k d (ec53842_1252_1_12387 k d (ec53842_1252_1_16136 d)) (ec53842_1252_1_13319 k d)

private theorem ec53842_1252_1_16163 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12481 k d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12481 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k d : Nat) ↦ ec53842_1252_1_12861 k d (ec53842_1252_1_13182 k d (ec53842_1252_1_12405 d (ec53842_1252_1_11945 d (ec53842_1252_1_11941 d (ec53842_1252_1_16136 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))

private theorem ec53842_1252_1_16171 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_13329 k d s hs (ec53842_1252_1_16162 k d)

private theorem ec53842_1252_1_16188 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_2400 (ec53842_1252_1_14644 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_2400 (ec53842_1252_1_12130 k) (ec53842_1252_1_14644 ι ec_h0 C c k d) (ec53842_1252_1_16095 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16200 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_12167 d (ec53842_1252_1_1568 (ec53842_1252_1_12593 d) (ec53842_1252_1_2737 ec53842_1252_1_7192) ec53842_1252_1_958 (ec53842_1252_1_11873 d) ec53842_1252_1_2022 ec53842_1252_1_1990 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12736 d) ec53842_1252_1_576 ec53842_1252_1_1698 (nat_lit 2) (ec53842_1252_1_12717 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_1252_1_14764 d))) (ec53842_1252_1_12781 d ec53842_1252_1_150 (ec53842_1252_1_11873 d) ec53842_1252_1_1392 (ec53842_1252_1_14481 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_12817 d ec53842_1252_1_2689 ec53842_1252_1_7192 Bool.false Bool.false (ec53842_1252_1_12820 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 d) (nat_lit 0) ec53842_1252_1_2387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12736 d)) (ec53842_1252_1_12717 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12315 d) (ec53842_1252_1_12770 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec53842_1252_1_12817 d ec53842_1252_1_3716 ec53842_1252_1_5218 Bool.false Bool.false (ec53842_1252_1_12820 d ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_2095 ec53842_1252_1_2264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12736 d) ec53842_1252_1_576 ec53842_1252_1_1655 (nat_lit 2) (ec53842_1252_1_12781 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_1252_1_14764 d))) (ec53842_1252_1_12717 d ec53842_1252_1_387 ec53842_1252_1_2622 (ec53842_1252_1_12071 d) (ec53842_1252_1_13944 d)) ec53842_1252_1_6107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12736 d) (ec53842_1252_1_11880 d) (ec53842_1252_1_11873 d) ec53842_1252_1_4086 ec53842_1252_1_1963 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12736 d) (ec53842_1252_1_239 d) ec53842_1252_1_2622 ec53842_1252_1_2544 ec53842_1252_1_2311 (ec53842_1252_1_12781 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12315 d) (ec53842_1252_1_12770 d)) (ec53842_1252_1_12781 d ec53842_1252_1_387 ec53842_1252_1_2622 (ec53842_1252_1_12071 d) (ec53842_1252_1_13944 d))) (ec53842_1252_1_12717 d ec53842_1252_1_150 (ec53842_1252_1_11873 d) ec53842_1252_1_1392 (ec53842_1252_1_14481 d)) (ec53842_1252_1_11771 d)))))

private theorem ec53842_1252_1_16211 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_4251 (ec53842_1252_1_15630 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_4251 (ec53842_1252_1_12446 d) (ec53842_1252_1_15630 ι ec_h0 C c k d s) (ec53842_1252_1_15689 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16256 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_2276 (ec53842_1252_1_14472 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_2276 (ec53842_1252_1_11842 k) (ec53842_1252_1_14472 ι ec_h0 C c d) (ec53842_1252_1_16188 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16257 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3034 ec53842_1252_1_2276) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15166 ι ec_h0 C c k d ec53842_1252_1_2276 (ec53842_1252_1_11842 k) (ec53842_1252_1_14472 ι ec_h0 C c d) (ec53842_1252_1_16188 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16322 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_2093 (ec53842_1252_1_14254 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_2093 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_14254 ι ec_h0 d) (ec53842_1252_1_16256 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16357 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_1618 (ec53842_1252_1_14125 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_1618 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_14125 ι ec_h0 d) (ec53842_1252_1_16322 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16370 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_4113 (ec53842_1252_1_15595 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_4113 (ec53842_1252_1_12769 k d) (ec53842_1252_1_15595 ι ec_h0 C c k d s) (ec53842_1252_1_16211 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16371 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_12691 k d (ec53842_1252_1_11956 ι ec_h0 C c (ec53842_1252_1_239 k) (ec53842_1252_1_11947 ι ec_h0 C c) (ec53842_1252_1_11969 ι ec_h0 C c (nat_lit 3) (ec53842_1252_1_239 k) (ec53842_1252_1_13687 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_1010 (ec53842_1252_1_12404 d) (ec53842_1252_1_1816 ec53842_1252_1_5517) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12212 d) (nat_lit 0) ec53842_1252_1_1832 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12491 d)) (ec53842_1252_1_12483 d ec53842_1252_1_519 (ec53842_1252_1_12212 d) ec53842_1252_1_4563 (ec53842_1252_1_12525 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_12657 d ec53842_1252_1_1546 ec53842_1252_1_5517 Bool.false Bool.true (ec53842_1252_1_12627 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_12673 d) (ec53842_1252_1_12519 d (nat_lit 1) ec53842_1252_1_859 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14137 d)) ec53842_1252_1_1806) (ec53842_1252_1_12657 d ec53842_1252_1_1970 ec53842_1252_1_4435 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12491 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2752 (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_12673 d) (ec53842_1252_1_12519 d ec53842_1252_1_62 ec53842_1252_1_2752 ec53842_1252_1_2058 (ec53842_1252_1_13720 d)) ec53842_1252_1_7811) (ec53842_1252_1_12627 d ec53842_1252_1_3982 (ec53842_1252_1_12212 d) ec53842_1252_1_3085 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12491 d) ec53842_1252_1_859 ec53842_1252_1_3021 ec53842_1252_1_1097 ec53842_1252_1_1959 (ec53842_1252_1_12483 d (nat_lit 1) ec53842_1252_1_859 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14137 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12491 d) ec53842_1252_1_2752 ec53842_1252_1_1565 (nat_lit 1) (ec53842_1252_1_12483 d ec53842_1252_1_62 ec53842_1252_1_2752 ec53842_1252_1_2058 (ec53842_1252_1_13720 d)))) (ec53842_1252_1_12519 d ec53842_1252_1_519 (ec53842_1252_1_12212 d) ec53842_1252_1_4563 (ec53842_1252_1_12525 d)) (ec53842_1252_1_16200 d)))))

private theorem ec53842_1252_1_16375 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_13188 k d (ec53842_1252_1_16371 ι ec_h0 C c S k genericMarker d)

private theorem ec53842_1252_1_16379 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12362 k (ec53842_1252_1_13331 k (ec53842_1252_1_12356 k (ec53842_1252_1_14833 ι ec_h0 C c S k genericMarker)) (ec53842_1252_1_15599 k (ec53842_1252_1_15865 k (ec53842_1252_1_13227 k (ec53842_1252_1_15403 k (ec53842_1252_1_1290 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_12400 k) (ec53842_1252_1_1061 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_5748 ec53842_1252_1_914 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_1426 ec53842_1252_1_1929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12028 ι ec_h0 C c) ec53842_1252_1_576 ec53842_1252_1_1236 (nat_lit 2097152) (ec53842_1252_1_12019 ι ec_h0 C c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_12017 ι ec_h0 C c))) (ec53842_1252_1_11949 ι ec_h0 C c ec53842_1252_1_346 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_4299 (ec53842_1252_1_11950 ι ec_h0 C c)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12028 ι ec_h0 C c) ec53842_1252_1_3365 ec53842_1252_1_3416 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_12028 ι ec_h0 C c) ec53842_1252_1_3002 Bool.false (nat_lit 1048575) (ec53842_1252_1_12013 ι ec_h0 C c ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1508 ec53842_1252_1_1729 (ec53842_1252_1_12024 ι ec_h0 C c ec53842_1252_1_576 ec53842_1252_1_1229 (nat_lit 2) (ec53842_1252_1_11949 ι ec_h0 C c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_12017 ι ec_h0 C c))) (ec53842_1252_1_12019 ι ec_h0 C c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_12034 ι ec_h0 C c)) ec53842_1252_1_6107)) (ec53842_1252_1_12013 ι ec_h0 C c ec53842_1252_1_2894 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_2059 ec53842_1252_1_2021 (ec53842_1252_1_12024 ι ec_h0 C c ec53842_1252_1_2622 ec53842_1252_1_1416 (nat_lit 1048576) (ec53842_1252_1_11949 ι ec_h0 C c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_12034 ι ec_h0 C c))) (ec53842_1252_1_12019 ι ec_h0 C c ec53842_1252_1_346 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_4299 (ec53842_1252_1_11950 ι ec_h0 C c)) (ec53842_1252_1_12005 ι ec_h0 C c ec53842_1252_1_2622 (ec53842_1252_1_12011 ι ec_h0 C c ec53842_1252_1_960 ec53842_1252_1_2835 (ec53842_1252_1_9536 ι ec_h0 C c))).1))) (ec53842_1252_1_14780 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_15290 k)))))

private theorem ec53842_1252_1_16387 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12212 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_12427 d (ec53842_1252_1_1444 (ec53842_1252_1_12431 d) ec53842_1252_1_7942 ec53842_1252_1_576 (ec53842_1252_1_12212 d) ec53842_1252_1_1429 ec53842_1252_1_2427 (ec53842_1252_1_14717 d) (ec53842_1252_1_13710 d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_12979 d Bool.false (ec53842_1252_1_14912 d) (ec53842_1252_1_12970 d Bool.false (ec53842_1252_1_15280 d) (ec53842_1252_1_12641 d ec53842_1252_1_3982 (ec53842_1252_1_12212 d) ec53842_1252_1_3810 ec53842_1252_1_2412 (ec53842_1252_1_15278 d) (ec53842_1252_1_13753 d) (ec53842_1252_1_16200 d)))))

private theorem ec53842_1252_1_16397 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_1058 (ec53842_1252_1_13721 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_1058 (ec53842_1252_1_12354 d) (ec53842_1252_1_13721 ι ec_h0 d) (ec53842_1252_1_16357 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16417 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) ec53842_1252_1_2752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3034 ec53842_1252_1_661) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15166 ι ec_h0 C c k d ec53842_1252_1_661 ec53842_1252_1_2752 (ec53842_1252_1_13563 ι ec_h0 d) (ec53842_1252_1_16397 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16418 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_661 (ec53842_1252_1_13563 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_661 ec53842_1252_1_2752 (ec53842_1252_1_13563 ι ec_h0 d) (ec53842_1252_1_16397 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16446 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_375 (ec53842_1252_1_13194 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_375 (ec53842_1252_1_11774 ι ec_h0) (ec53842_1252_1_13194 ι ec_h0 d) (ec53842_1252_1_16418 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16455 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_3888 (ec53842_1252_1_15466 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_3888 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15466 ι ec_h0 C c k d s) (ec53842_1252_1_16370 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16457 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_99 ec53842_1252_1_1674 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15169 ι ec_h0 C c k d ec53842_1252_1_99 (ec53842_1252_1_12840 ι ec_h0 d) ec53842_1252_1_1674 (ec53842_1252_1_16446 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16467 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3034 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15166 ι ec_h0 C c k d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 332306998941393264965510945419558916)) (ec53842_1252_1_16457 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16476 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_3165) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15176 ι ec_h0 C c k d ec53842_1252_1_576 ec53842_1252_1_3165 (nat_lit 1048576) (ec53842_1252_1_16467 ι ec_h0 C c k d)

private theorem ec53842_1252_1_16492 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_3664 (ec53842_1252_1_15387 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_3664 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15387 ι ec_h0 C c k d s) (ec53842_1252_1_16455 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16501 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_13535 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_14371 ι ec_h0 C c d) ec53842_1252_1_6205 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_13535 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_1832 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_14419 ι ec_h0 C c d)) (ec53842_1252_1_14426 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_13656 ι ec_h0 C c d) (ec53842_1252_1_14414 ι ec_h0 C c d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_14444 ι ec_h0 C c d ec53842_1252_1_1546 ec53842_1252_1_5382 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_14419 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12613 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_14449 ι ec_h0 C c d) (ec53842_1252_1_14421 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15654 ι ec_h0 C c d)) (ec53842_1252_1_12692 ι ec_h0 C c d)) (ec53842_1252_1_14444 ι ec_h0 C c d ec53842_1252_1_1970 ec53842_1252_1_4187 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_14419 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12705 ι ec_h0 d) (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_14449 ι ec_h0 C c d) (ec53842_1252_1_14421 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15392 ι ec_h0 C c d)) (ec53842_1252_1_14214 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_14419 ι ec_h0 C c d) (ec53842_1252_1_13558 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_2803 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_14419 ι ec_h0 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1097 ec53842_1252_1_1565 (ec53842_1252_1_14426 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15654 ι ec_h0 C c d)) (ec53842_1252_1_14426 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15392 ι ec_h0 C c d))) (ec53842_1252_1_14421 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_13656 ι ec_h0 C c d) (ec53842_1252_1_14414 ι ec_h0 C c d)) (ec53842_1252_1_13474 ι ec_h0 C c d))))

private theorem ec53842_1252_1_16529 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_3394 (ec53842_1252_1_15313 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_3394 (ec53842_1252_1_12605 ι ec_h0 d) (ec53842_1252_1_15313 ι ec_h0 C c k d s) (ec53842_1252_1_16492 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16548 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_3244 (ec53842_1252_1_15277 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_3244 (ec53842_1252_1_12644 ι ec_h0 d) (ec53842_1252_1_15277 ι ec_h0 C c k d s) (ec53842_1252_1_16529 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16572 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_3091 (ec53842_1252_1_15228 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_3091 (ec53842_1252_1_12481 k d) (ec53842_1252_1_15228 ι ec_h0 C c k d s) (ec53842_1252_1_16548 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16573 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)) (ec53842_1252_1_12481 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4402 ec53842_1252_1_3091) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_3091 (ec53842_1252_1_12481 k d) (ec53842_1252_1_15228 ι ec_h0 C c k d s) (ec53842_1252_1_16548 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16592 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_2805 (ec53842_1252_1_15148 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_2805 (ec53842_1252_1_12351 k d) (ec53842_1252_1_15148 ι ec_h0 C c k d s) (ec53842_1252_1_16572 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16616 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_2612 (ec53842_1252_1_14726 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_2612 (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_14726 ι ec_h0 k d s) (ec53842_1252_1_16592 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16629 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_2495 (ec53842_1252_1_14471 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_2495 (ec53842_1252_1_12672 ι ec_h0 d) (ec53842_1252_1_14471 ι ec_h0 k d s) (ec53842_1252_1_16616 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16647 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_2310 (ec53842_1252_1_14215 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_2310 (ec53842_1252_1_12130 k) (ec53842_1252_1_14215 ι ec_h0 k d s) (ec53842_1252_1_16629 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16663 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_1939 (ec53842_1252_1_13751 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_1939 (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_13751 k d s) (ec53842_1252_1_16647 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16673 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_1464 (ec53842_1252_1_13374 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_1464 (ec53842_1252_1_11842 k) (ec53842_1252_1_13374 k d s) (ec53842_1252_1_16663 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16684 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_1233 (ec53842_1252_1_12880 k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_1233 (ec53842_1252_1_11852 s) (ec53842_1252_1_12880 k d) (ec53842_1252_1_16673 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16701 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_724 ec53842_1252_1_5586 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_724 (ec53842_1252_1_12376 k d) ec53842_1252_1_5586 (ec53842_1252_1_16684 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16714 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_351 ec53842_1252_1_3137 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_351 ec53842_1252_1_2752 ec53842_1252_1_3137 (ec53842_1252_1_16701 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16723 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_55 ec53842_1252_1_1473 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15690 ι ec_h0 C c k d s ec53842_1252_1_55 ec53842_1252_1_859 ec53842_1252_1_1473 (ec53842_1252_1_16714 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16733 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4402 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15691 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3486039150627630854304923914368)) (ec53842_1252_1_16723 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16741 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_4599) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15706 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_4599 (nat_lit 1048576) (ec53842_1252_1_16733 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16838 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add ec53842_1252_1_6154 ec53842_1252_1_9801) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15178 ι ec_h0 C c k d ec53842_1252_1_6154 ec53842_1252_1_9801 Bool.false Bool.true (ec53842_1252_1_15180 ι ec_h0 C c k d ec53842_1252_1_5918 Bool.false (nat_lit 412316860415) (ec53842_1252_1_15175 ι ec_h0 C c k d ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_3941 ec53842_1252_1_3165 (ec53842_1252_1_15172 ι ec_h0 C c k d ec53842_1252_1_661 ec53842_1252_1_2752 (ec53842_1252_1_13563 ι ec_h0 d) (ec53842_1252_1_16397 ι ec_h0 C c k d)) (ec53842_1252_1_16467 ι ec_h0 C c k d) ec53842_1252_1_3977)) (ec53842_1252_1_15178 ι ec_h0 C c k d ec53842_1252_1_7035 ec53842_1252_1_8103 Bool.false Bool.true (ec53842_1252_1_15174 ι ec_h0 C c k d (ec53842_1252_1_11715 ι ec_h0) (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_4379 ec53842_1252_1_4478 (ec53842_1252_1_15179 ι ec_h0 C c k d (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_4190 (nat_lit 1048576) (ec53842_1252_1_15172 ι ec_h0 C c k d ec53842_1252_1_1618 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_14125 ι ec_h0 d) (ec53842_1252_1_16322 ι ec_h0 C c k d))) (ec53842_1252_1_15166 ι ec_h0 C c k d ec53842_1252_1_2093 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_14254 ι ec_h0 d) (ec53842_1252_1_16256 ι ec_h0 C c k d)) (ec53842_1252_1_12048 ι ec_h0 C c)) (ec53842_1252_1_15180 ι ec_h0 C c k d ec53842_1252_1_7981 Bool.true (nat_lit 1048575) (ec53842_1252_1_15181 ι ec_h0 C c k d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_11774 ι ec_h0)) (ec53842_1252_1_11768 ι ec_h0 ec53842_1252_1_965) ec53842_1252_1_3916 ec53842_1252_1_6393 (ec53842_1252_1_15179 ι ec_h0 C c k d (ec53842_1252_1_11774 ι ec_h0) ec53842_1252_1_3690 (nat_lit 65536) (ec53842_1252_1_15172 ι ec_h0 C c k d ec53842_1252_1_375 (ec53842_1252_1_11774 ι ec_h0) (ec53842_1252_1_13194 ι ec_h0 d) (ec53842_1252_1_16418 ι ec_h0 C c k d))) (ec53842_1252_1_15177 ι ec_h0 C c k d (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_965 ec53842_1252_1_4288 ec53842_1252_1_3549 (ec53842_1252_1_15166 ι ec_h0 C c k d ec53842_1252_1_1618 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_14125 ι ec_h0 d) (ec53842_1252_1_16322 ι ec_h0 C c k d)) (ec53842_1252_1_16476 ι ec_h0 C c k d)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_11760 ι ec_h0)).2.1 (ec53842_1252_1_11775 ι ec_h0)))))

private theorem ec53842_1252_1_16847 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12982 ι ec_h0 d) ec53842_1252_1_3021) (Nat.add ec53842_1252_1_5487 ec53842_1252_1_5143) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15702 ι ec_h0 C c k d s (ec53842_1252_1_12982 ι ec_h0 d) ec53842_1252_1_3021 ec53842_1252_1_5487 ec53842_1252_1_5143 (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_1939 (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_13751 k d s) (ec53842_1252_1_16647 ι ec_h0 C c k d s)) (ec53842_1252_1_15706 ι ec_h0 C c k d s ec53842_1252_1_2752 ec53842_1252_1_4955 (nat_lit 1) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_351 ec53842_1252_1_2752 ec53842_1252_1_3137 (ec53842_1252_1_16701 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_16852 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12376 k d) (ec53842_1252_1_11852 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5079 ec53842_1252_1_5276) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15701 ι ec_h0 C c k d s (ec53842_1252_1_12376 k d) (ec53842_1252_1_11852 s) ec53842_1252_1_5079 ec53842_1252_1_5276 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_724 (ec53842_1252_1_12376 k d) ec53842_1252_1_5586 (ec53842_1252_1_16684 ι ec_h0 C c k d s)) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_1233 (ec53842_1252_1_11852 s) (ec53842_1252_1_12880 k d) (ec53842_1252_1_16673 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16865 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add ec53842_1252_1_8611 ec53842_1252_1_10195) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_15178 ι ec_h0 C c k d ec53842_1252_1_8611 ec53842_1252_1_10195 Bool.true Bool.true (ec53842_1252_1_15180 ι ec_h0 C c k d ec53842_1252_1_8534 Bool.true (nat_lit 68719476734) (ec53842_1252_1_15181 ι ec_h0 C c k d (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) ec53842_1252_1_4900 ec53842_1252_1_6632 (ec53842_1252_1_15179 ι ec_h0 C c k d (ec53842_1252_1_12130 k) ec53842_1252_1_4727 (nat_lit 65536) (ec53842_1252_1_15172 ι ec_h0 C c k d ec53842_1252_1_2400 (ec53842_1252_1_12130 k) (ec53842_1252_1_14644 ι ec_h0 C c k d) (ec53842_1252_1_16095 ι ec_h0 C c k d))) (ec53842_1252_1_15177 ι ec_h0 C c k d (ec53842_1252_1_11842 k) ec53842_1252_1_965 ec53842_1252_1_4587 ec53842_1252_1_3549 (ec53842_1252_1_16257 ι ec_h0 C c k d) (ec53842_1252_1_16476 ι ec_h0 C c k d)) (ec53842_1252_1_14810 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_15178 ι ec_h0 C c k d ec53842_1252_1_6863 ec53842_1252_1_9074 Bool.true Bool.false (ec53842_1252_1_15180 ι ec_h0 C c k d ec53842_1252_1_6695 Bool.true (nat_lit 4503599627304959) (ec53842_1252_1_15181 ι ec_h0 C c k d ec53842_1252_1_945 (ec53842_1252_1_12130 k) ec53842_1252_1_3548 ec53842_1252_1_4783 (ec53842_1252_1_15179 ι ec_h0 C c k d ec53842_1252_1_576 ec53842_1252_1_3335 (nat_lit 18446744073709551616) (ec53842_1252_1_15172 ι ec_h0 C c k d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 332306998941393264965510945419558916)) (ec53842_1252_1_16457 ι ec_h0 C c k d))) (ec53842_1252_1_15166 ι ec_h0 C c k d ec53842_1252_1_2400 (ec53842_1252_1_12130 k) (ec53842_1252_1_14644 ι ec_h0 C c k d) (ec53842_1252_1_16095 ι ec_h0 C c k d)) (ec53842_1252_1_16379 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_15180 ι ec_h0 C c k d ec53842_1252_1_9020 Bool.false (nat_lit 68719476735) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d) (ec53842_1252_1_12902 k d) (ec53842_1252_1_12769 k d) ec53842_1252_1_7599 ec53842_1252_1_4892 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d) (ec53842_1252_1_11842 k) (ec53842_1252_1_12446 d) ec53842_1252_1_4608 ec53842_1252_1_5063 (ec53842_1252_1_15172 ι ec_h0 C c k d ec53842_1252_1_2276 (ec53842_1252_1_11842 k) (ec53842_1252_1_14472 ι ec_h0 C c d) (ec53842_1252_1_16188 ι ec_h0 C c k d)) (ec53842_1252_1_15172 ι ec_h0 C c k d ec53842_1252_1_2800 (ec53842_1252_1_12446 d) (ec53842_1252_1_14987 ι ec_h0 C c k d) (ec53842_1252_1_15171 ι ec_h0 C c k d))) (ec53842_1252_1_15166 ι ec_h0 C c k d ec53842_1252_1_2631 (ec53842_1252_1_12769 k d) (ec53842_1252_1_14748 ι ec_h0 C c k d) (ec53842_1252_1_15876 ι ec_h0 C c k d)) (ec53842_1252_1_16375 ι ec_h0 C c S k genericMarker d))))

private theorem ec53842_1252_1_16867 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4815 ec53842_1252_1_5671) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15695 ι ec_h0 C c k d s ec53842_1252_1_945 (ec53842_1252_1_12130 k) ec53842_1252_1_4815 ec53842_1252_1_5671 (ec53842_1252_1_15705 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_4613 (nat_lit 18446744073709551616) (ec53842_1252_1_15688 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3486039150627630854304923914368)) (ec53842_1252_1_16723 ι ec_h0 C c k d s))) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_2310 (ec53842_1252_1_12130 k) (ec53842_1252_1_14215 ι ec_h0 k d s) (ec53842_1252_1_16629 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16873 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) ec53842_1252_1_10904 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add ec53842_1252_1_10908 ec53842_1252_1_10904) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_15178 ι ec_h0 C c k d ec53842_1252_1_10908 ec53842_1252_1_10904 Bool.true Bool.false (ec53842_1252_1_16865 ι ec_h0 C c S k genericMarker d)

private theorem ec53842_1252_1_16895 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12973 k d) (ec53842_1252_1_12724 k d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6944 ec53842_1252_1_8266) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15695 ι ec_h0 C c k d s (ec53842_1252_1_12973 k d) (ec53842_1252_1_12724 k d) ec53842_1252_1_6944 ec53842_1252_1_8266 (ec53842_1252_1_15705 ι ec_h0 C c k d s (ec53842_1252_1_12769 k d) ec53842_1252_1_6849 (nat_lit 65536) (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_4113 (ec53842_1252_1_12769 k d) (ec53842_1252_1_15595 ι ec_h0 C c k d s) (ec53842_1252_1_16211 ι ec_h0 C c k d s))) (ec53842_1252_1_15702 ι ec_h0 C c k d s (ec53842_1252_1_12481 k d) ec53842_1252_1_965 ec53842_1252_1_6273 ec53842_1252_1_4774 (ec53842_1252_1_16573 ι ec_h0 C c k d s) (ec53842_1252_1_16741 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16898 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5079 ec53842_1252_1_5276) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_16852 ι ec_h0 C c k d s (ec53842_1252_1_16171 k d s hs)

private theorem ec53842_1252_1_16916 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_5405 ec53842_1252_1_4774) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15702 ι ec_h0 C c k d s (ec53842_1252_1_11842 k) ec53842_1252_1_965 ec53842_1252_1_5405 ec53842_1252_1_4774 (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_1464 (ec53842_1252_1_11842 k) (ec53842_1252_1_13374 k d s) (ec53842_1252_1_16663 ι ec_h0 C c k d s)) (ec53842_1252_1_16741 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16927 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 15)) ec53842_1252_1_7889) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_7889 Bool.false (nat_lit 15) (ec53842_1252_1_16898 ι ec_h0 C c k d s hs)

private theorem ec53842_1252_1_16947 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) ec53842_1252_1_8456 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8029 ec53842_1252_1_8456) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_8029 ec53842_1252_1_8456 Bool.false Bool.true (ec53842_1252_1_16927 ι ec_h0 C c k d s hs)

private theorem ec53842_1252_1_16957 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6944 ec53842_1252_1_8266) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16895 ι ec_h0 C c k d s (ec53842_1252_1_16163 k d)

private theorem ec53842_1252_1_16963 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real ec53842_1252_1_2752 ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4903 ec53842_1252_1_4599) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15704 ι ec_h0 C c k d s ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_4903 ec53842_1252_1_4599 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_351 ec53842_1252_1_2752 ec53842_1252_1_3137 (ec53842_1252_1_16701 ι ec_h0 C c k d s)) (ec53842_1252_1_16733 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16964 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4903 ec53842_1252_1_4599) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16963 ι ec_h0 C c k d s ec53842_1252_1_3977

private theorem ec53842_1252_1_16979 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4815 ec53842_1252_1_5671) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16867 ι ec_h0 C c k d s (ec53842_1252_1_16379 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_16984 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 10)) ec53842_1252_1_9841) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_9841 Bool.true (nat_lit 10) (ec53842_1252_1_16957 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16988 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 159)) ec53842_1252_1_7470) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_7470 Bool.false (nat_lit 159) (ec53842_1252_1_16964 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17003 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 47244640255)) ec53842_1252_1_7992) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_7992 Bool.true (nat_lit 47244640255) (ec53842_1252_1_16979 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17009 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) ec53842_1252_1_8121 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9887 ec53842_1252_1_8121) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_9887 ec53842_1252_1_8121 Bool.true Bool.true (ec53842_1252_1_16984 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17014 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) ec53842_1252_1_8447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7606 ec53842_1252_1_8447) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_7606 ec53842_1252_1_8447 Bool.false Bool.false (ec53842_1252_1_16988 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17028 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_13150 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6698 ec53842_1252_1_8047) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15701 ι ec_h0 C c k d s (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_13150 ι ec_h0 d) ec53842_1252_1_6698 ec53842_1252_1_8047 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_3888 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15466 ι ec_h0 C c k d s) (ec53842_1252_1_16370 ι ec_h0 C c k d s)) (ec53842_1252_1_16847 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17089 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5027 ec53842_1252_1_5193) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_5027 ec53842_1252_1_5193 Bool.true Bool.false (ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_4739 Bool.true (nat_lit 871509787656907712773057675103) (ec53842_1252_1_15695 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_4599 (ec53842_1252_1_15703 ι ec_h0 C c k d s) (ec53842_1252_1_16733 ι ec_h0 C c k d s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_4917 Bool.false (nat_lit 720895) (ec53842_1252_1_15698 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_4772 (ec53842_1252_1_15703 ι ec_h0 C c k d s) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_55 ec53842_1252_1_859 ec53842_1252_1_1473 (ec53842_1252_1_16714 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true)))

private theorem ec53842_1252_1_17107 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) ec53842_1252_1_10070 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7848 ec53842_1252_1_10070) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_7848 ec53842_1252_1_10070 Bool.true Bool.false (ec53842_1252_1_17089 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17111 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8856 ec53842_1252_1_8990) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_8856 ec53842_1252_1_8990 Bool.false Bool.false (ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_8769 Bool.false (nat_lit 159) (ec53842_1252_1_15704 ι ec_h0 C c k d s (ec53842_1252_1_12672 ι ec_h0 d) (ec53842_1252_1_12644 ι ec_h0 d) ec53842_1252_1_5858 ec53842_1252_1_6368 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_2495 (ec53842_1252_1_12672 ι ec_h0 d) (ec53842_1252_1_14471 ι ec_h0 k d s) (ec53842_1252_1_16616 ι ec_h0 C c k d s)) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_3244 (ec53842_1252_1_12644 ι ec_h0 d) (ec53842_1252_1_15277 ι ec_h0 C c k d s) (ec53842_1252_1_16529 ι ec_h0 C c k d s)) (ec53842_1252_1_13650 ι ec_h0 d))) (ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_8927 Bool.false (nat_lit 15) (ec53842_1252_1_15704 ι ec_h0 C c k d s (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_13674 ι ec_h0 C c d) ec53842_1252_1_5997 ec53842_1252_1_6591 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_2612 (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_14726 ι ec_h0 k d s) (ec53842_1252_1_16592 ι ec_h0 C c k d s)) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_3664 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15387 ι ec_h0 C c k d s) (ec53842_1252_1_16455 ι ec_h0 C c k d s)) (ec53842_1252_1_14814 ι ec_h0 C c d)))

private theorem ec53842_1252_1_17131 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) ec53842_1252_1_11122 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10565 ec53842_1252_1_11122) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_10565 ec53842_1252_1_11122 Bool.false Bool.false (ec53842_1252_1_17111 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17170 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add ec53842_1252_1_8458 ec53842_1252_1_10458) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_15178 ι ec_h0 C c k d ec53842_1252_1_8458 ec53842_1252_1_10458 Bool.true Bool.true (ec53842_1252_1_15178 ι ec_h0 C c k d ec53842_1252_1_7161 ec53842_1252_1_3793 Bool.true Bool.true (ec53842_1252_1_15181 ι ec_h0 C c k d (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_11842 k) ec53842_1252_1_4389 ec53842_1252_1_4587 (ec53842_1252_1_15172 ι ec_h0 C c k d ec53842_1252_1_2093 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_14254 ι ec_h0 d) (ec53842_1252_1_16256 ι ec_h0 C c k d)) (ec53842_1252_1_16257 ι ec_h0 C c k d) (ec53842_1252_1_14249 ι ec_h0 C c S k genericMarker)) (ec53842_1252_1_15180 ι ec_h0 C c k d ec53842_1252_1_3472 Bool.true (nat_lit 83076749735348316164814206227447807) (ec53842_1252_1_15181 ι ec_h0 C c k d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_3165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_15167 ι ec_h0 C c k d)) (ec53842_1252_1_16467 ι ec_h0 C c k d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_1252_1_16838 ι ec_h0 C c k d)

private theorem ec53842_1252_1_17176 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) ec53842_1252_1_11393 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add ec53842_1252_1_10990 ec53842_1252_1_11393) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_15178 ι ec_h0 C c k d ec53842_1252_1_10990 ec53842_1252_1_11393 Bool.true Bool.true (ec53842_1252_1_17170 ι ec_h0 C c S k genericMarker d)

private theorem ec53842_1252_1_17294 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5818 ec53842_1252_1_7827) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15695 ι ec_h0 C c k d s (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) ec53842_1252_1_5818 ec53842_1252_1_7827 (ec53842_1252_1_15705 ι ec_h0 C c k d s (ec53842_1252_1_12130 k) ec53842_1252_1_5723 (nat_lit 65536) (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_2310 (ec53842_1252_1_12130 k) (ec53842_1252_1_14215 ι ec_h0 k d s) (ec53842_1252_1_16629 ι ec_h0 C c k d s))) (ec53842_1252_1_16916 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17298 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5818 ec53842_1252_1_7827) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17294 ι ec_h0 C c k d s (ec53842_1252_1_14810 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17316 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 720895)) ec53842_1252_1_9356) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_9356 Bool.true (nat_lit 720895) (ec53842_1252_1_17298 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17360 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8904 ec53842_1252_1_10722) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_8904 ec53842_1252_1_10722 Bool.false Bool.false (ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_8838 Bool.false (nat_lit 15) (ec53842_1252_1_15698 ι ec_h0 C c k d s (ec53842_1252_1_12481 k d) (ec53842_1252_1_12351 k d) ec53842_1252_1_6227 ec53842_1252_1_6040 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_3091 (ec53842_1252_1_12481 k d) (ec53842_1252_1_15228 ι ec_h0 C c k d s) (ec53842_1252_1_16548 ι ec_h0 C c k d s)) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_2805 (ec53842_1252_1_12351 k d) (ec53842_1252_1_15148 ι ec_h0 C c k d s) (ec53842_1252_1_16572 ι ec_h0 C c k d s)) (ec53842_1252_1_12473 k d))) (ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_9071 ec53842_1252_1_9258 Bool.false Bool.false (ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_9001 Bool.false (nat_lit 159) (ec53842_1252_1_15704 ι ec_h0 C c k d s (ec53842_1252_1_12644 ι ec_h0 d) (ec53842_1252_1_12605 ι ec_h0 d) ec53842_1252_1_6383 ec53842_1252_1_6448 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_3244 (ec53842_1252_1_12644 ι ec_h0 d) (ec53842_1252_1_15277 ι ec_h0 C c k d s) (ec53842_1252_1_16529 ι ec_h0 C c k d s)) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_3394 (ec53842_1252_1_12605 ι ec_h0 d) (ec53842_1252_1_15313 ι ec_h0 C c k d s) (ec53842_1252_1_16492 ι ec_h0 C c k d s)) (ec53842_1252_1_12690 ι ec_h0 d))) (ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_9200 Bool.false (nat_lit 15) (ec53842_1252_1_15704 ι ec_h0 C c k d s (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_13672 ι ec_h0 C c d) ec53842_1252_1_6627 ec53842_1252_1_6847 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_3664 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15387 ι ec_h0 C c k d s) (ec53842_1252_1_16455 ι ec_h0 C c k d s)) (ec53842_1252_1_15706 ι ec_h0 C c k d s (ec53842_1252_1_13602 ι ec_h0 C c d) ec53842_1252_1_6667 (nat_lit 10) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_3888 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15466 ι ec_h0 C c k d s) (ec53842_1252_1_16370 ι ec_h0 C c k d s))) (ec53842_1252_1_13838 ι ec_h0 C c d))))

private theorem ec53842_1252_1_17524 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7606 ec53842_1252_1_8447) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17014 ι ec_h0 C c k d s (ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_8333 Bool.false (nat_lit 15) (ec53842_1252_1_15698 ι ec_h0 C c k d s (ec53842_1252_1_12351 k d) (ec53842_1252_1_12376 k d) ec53842_1252_1_6082 ec53842_1252_1_5059 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_2805 (ec53842_1252_1_12351 k d) (ec53842_1252_1_15148 ι ec_h0 C c k d s) (ec53842_1252_1_16572 ι ec_h0 C c k d s)) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_724 (ec53842_1252_1_12376 k d) ec53842_1252_1_5586 (ec53842_1252_1_16684 ι ec_h0 C c k d s)) (ec53842_1252_1_13404 k d)))

private theorem ec53842_1252_1_17616 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9887 ec53842_1252_1_8121) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17009 ι ec_h0 C c k d s (ec53842_1252_1_17003 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17622 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) ec53842_1252_1_11243 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10747 ec53842_1252_1_11243) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_10747 ec53842_1252_1_11243 Bool.true Bool.true (ec53842_1252_1_17616 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17898 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8513 ec53842_1252_1_9387) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_8513 ec53842_1252_1_9387 Bool.false Bool.true (ec53842_1252_1_15696 ι ec_h0 C c k d s ec53842_1252_1_8425 Bool.false (nat_lit 159) (ec53842_1252_1_15701 ι ec_h0 C c k d s (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_12672 ι ec_h0 d) ec53842_1252_1_5516 ec53842_1252_1_5840 (ec53842_1252_1_15688 ι ec_h0 C c k d s ec53842_1252_1_1939 (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_13751 k d s) (ec53842_1252_1_16647 ι ec_h0 C c k d s)) (ec53842_1252_1_15691 ι ec_h0 C c k d s ec53842_1252_1_2495 (ec53842_1252_1_12672 ι ec_h0 d) (ec53842_1252_1_14471 ι ec_h0 k d s) (ec53842_1252_1_16616 ι ec_h0 C c k d s)) (ec53842_1252_1_15065 ι ec_h0 d))) (ec53842_1252_1_17316 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17924 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) ec53842_1252_1_10194 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10628 ec53842_1252_1_10194) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_10628 ec53842_1252_1_10194 Bool.true Bool.true (ec53842_1252_1_17898 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18240 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10565 ec53842_1252_1_11122) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17131 ι ec_h0 C c k d s (ec53842_1252_1_17360 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18345 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7848 ec53842_1252_1_10070) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17107 ι ec_h0 C c k d s (ec53842_1252_1_17524 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18374 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) ec53842_1252_1_11397 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10777 ec53842_1252_1_11397) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_10777 ec53842_1252_1_11397 Bool.true Bool.false (ec53842_1252_1_18345 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18634 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10777 ec53842_1252_1_11397) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18374 ι ec_h0 C c k d s (ec53842_1252_1_18240 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18638 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) ec53842_1252_1_11564 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11509 ec53842_1252_1_11564) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s ec53842_1252_1_11509 ec53842_1252_1_11564 Bool.true Bool.true (ec53842_1252_1_18634 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18799 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1234 d_1) :=
  fun (k d : Nat) ↦ ec53842_1252_1_14111 k d

private theorem ec53842_1252_1_18800 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630412) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630412) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630412) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1234 d_1) :=
  fun (k d : Nat) ↦ ec53842_1252_1_14114 k d

private theorem ec53842_1252_1_18806 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_14099 k d

private theorem ec53842_1252_1_18808 :
    ∀ (k d n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) ec53842_1252_1_576 ec53842_1252_1_1063 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1063) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13951 k d

private theorem ec53842_1252_1_18811 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099298156548) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_818 d_1) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13891 k d

private theorem ec53842_1252_1_18812 :
    ∀ (k d : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12481 k d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12481 k d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12481 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 5) y) :=
  fun (k d : Nat) ↦ ec53842_1252_1_12787 k d

private theorem ec53842_1252_1_18813 :
    ∀ (k d k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14082 k d) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14082 k d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14082 k d) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k d : Nat) ↦ ec53842_1252_1_14122 k d

private theorem ec53842_1252_1_18814 :
    ∀ (k d : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13914 k d

private theorem ec53842_1252_1_18818 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13892 k d

private theorem ec53842_1252_1_18821 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) ec53842_1252_1_443 (ec53842_1252_1_12950 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_15066 k d

private theorem ec53842_1252_1_18822 :
    ∀ (k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099298156548) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099298156548) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099298156548) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_818 d_1) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13890 k d

private theorem ec53842_1252_1_18824 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) ec53842_1252_1_166 ec53842_1252_1_1579 :=
  fun (k d : Nat) ↦ ec53842_1252_1_15606 k d

private theorem ec53842_1252_1_18825 :
    ∀ (k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13895 k d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13895 k d) (Nat.add k_1 l) Bool.true :=
  fun (k d : Nat) ↦ ec53842_1252_1_13912 k d

private theorem ec53842_1252_1_18827 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) ec53842_1252_1_700 (ec53842_1252_1_13568 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_15233 k d

private theorem ec53842_1252_1_18828 :
    ∀ (k d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_818 (nat_lit 1)) :=
  fun (k d : Nat) ↦ ec53842_1252_1_15442 k d

private theorem ec53842_1252_1_18834 :
    ∀ (k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) ec53842_1252_1_485 (ec53842_1252_1_12388 k) :=
  fun (k d : Nat) ↦ ec53842_1252_1_15439 k d

private theorem ec53842_1252_1_18838 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13421 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13421 ι ec_h0 d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13421 ι ec_h0 d) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13519 ι ec_h0 d

private theorem ec53842_1252_1_18840 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13466 ι ec_h0 d

private theorem ec53842_1252_1_18845 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850048) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850048) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850048) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_371 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13476 ι ec_h0 d

private theorem ec53842_1252_1_18848 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) ec53842_1252_1_39 ec53842_1252_1_1627 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_14566 ι ec_h0 d

private theorem ec53842_1252_1_18850 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11760 ι ec_h0) → @LE.le Real Real.instLE (ec53842_1252_1_12129 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11760 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12129 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11760 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12129 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11760 ι ec_h0) → @LE.le Real Real.instLE (ec53842_1252_1_11760 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12129 d) → @LE.le Real Real.instLE (ec53842_1252_1_12129 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11760 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12129 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11760 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12129 d))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12995 ι ec_h0 d

private theorem ec53842_1252_1_18851 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850048) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850048) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850048) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_371 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13441 ι ec_h0 d

private theorem ec53842_1252_1_18852 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_16171 k d s hs

private theorem ec53842_1252_1_18857 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1209 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14342 ι ec_h0 C c d

private theorem ec53842_1252_1_18858 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1209 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_15928 ι ec_h0 C c d

private theorem ec53842_1252_1_18859 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1209 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14317 ι ec_h0 C c d

private theorem ec53842_1252_1_18861 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14457 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14457 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14478 ι ec_h0 C c d

private theorem ec53842_1252_1_18862 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13555 ι ec_h0 C c d

private theorem ec53842_1252_1_18863 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) (Nat.mul (Nat.succ n) k) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14359 ι ec_h0 C c d

private theorem ec53842_1252_1_18864 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14629 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14629 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14662 ι ec_h0 C c d

private theorem ec53842_1252_1_18867 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_686 (ec53842_1252_1_13788 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_15332 ι ec_h0 C c d

private theorem ec53842_1252_1_18873 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099293700140) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099293700140) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_767 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14647 ι ec_h0 C c d

private theorem ec53842_1252_1_18874 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14324 ι ec_h0 C c d

private theorem ec53842_1252_1_18878 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_731 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14468 ι ec_h0 C c d

private theorem ec53842_1252_1_18880 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_13535 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_16501 ι ec_h0 C c d

private theorem ec53842_1252_1_18882 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14373 ι ec_h0 C c d

private theorem ec53842_1252_1_18883 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14372 ι ec_h0 C c d

private theorem ec53842_1252_1_18887 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14353 ι ec_h0 C c d

private theorem ec53842_1252_1_18888 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) ec53842_1252_1_360 (ec53842_1252_1_13849 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_15465 ι ec_h0 C c d

private theorem ec53842_1252_1_18890 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) ec53842_1252_1_468 (ec53842_1252_1_13675 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_15409 ι ec_h0 C c d

private theorem ec53842_1252_1_18891 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) ec53842_1252_1_110 ec53842_1252_1_1661 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_15794 ι ec_h0 C c d

private theorem ec53842_1252_1_18892 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350099293700140) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350099293700140) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350099293700140) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_767 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14627 ι ec_h0 C c d

private theorem ec53842_1252_1_18894 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)) (ec53842_1252_1_13535 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_731 ec53842_1252_1_468) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_15407 ι ec_h0 C c d

private theorem ec53842_1252_1_18903 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) ec53842_1252_1_159 (ec53842_1252_1_12948 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_15685 ι ec_h0 C c d

private theorem ec53842_1252_1_18905 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14629 ι ec_h0 C c d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14629 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14674 ι ec_h0 C c d

private theorem ec53842_1252_1_18906 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14638 ι ec_h0 C c d

private theorem ec53842_1252_1_18907 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_471 ec53842_1252_1_4433 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_15612 ι ec_h0 C c d

private theorem ec53842_1252_1_18908 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_731 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14469 ι ec_h0 C c d

private theorem ec53842_1252_1_18909 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14364 ι ec_h0 C c d

private theorem ec53842_1252_1_18910 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) ec53842_1252_1_2752 ec53842_1252_1_3825 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2752) (Nat.mul n ec53842_1252_1_3825) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15188 ι ec_h0 C c k d

private theorem ec53842_1252_1_18911 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3034 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15172 ι ec_h0 C c k d

private theorem ec53842_1252_1_18912 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15177 ι ec_h0 C c k d

private theorem ec53842_1252_1_18913 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.mul (Nat.succ n) k_1) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15180 ι ec_h0 C c k d

private theorem ec53842_1252_1_18914 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3034 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15166 ι ec_h0 C c k d

private theorem ec53842_1252_1_18915 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add k_1 l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15178 ι ec_h0 C c k d

private theorem ec53842_1252_1_18916 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_375 (ec53842_1252_1_13194 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_16446 ι ec_h0 C c k d

private theorem ec53842_1252_1_18918 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_15174 ι ec_h0 C c k d

private theorem ec53842_1252_1_18919 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_1618 (ec53842_1252_1_14125 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_16357 ι ec_h0 C c k d

private theorem ec53842_1252_1_18920 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) ec53842_1252_1_2752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3034 ec53842_1252_1_661) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_16417 ι ec_h0 C c k d

private theorem ec53842_1252_1_18923 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4402 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15691 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18926 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_16379 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_18928 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_14810 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_18932 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15693 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18936 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15695 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18938 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15696 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18941 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15689 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18945 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4402 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15688 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18956 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_16375 ι ec_h0 C c S k genericMarker d

private theorem ec53842_1252_1_18957 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_16371 ι ec_h0 C c S k genericMarker d

private theorem ec53842_1252_1_18958 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13580 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s)) ↦ ec53842_1252_1_11918 s (ec53842_1252_1_13580 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe (ec53842_1252_1_13549 ι ec_h0 C c d) s h).1 (ec53842_1252_1_12660 k d s (ec53842_1252_1_16162 k d) (ec53842_1252_1_12385 k d s hs))

private theorem ec53842_1252_1_18959 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → @LT.lt Real Real.instLT ec53842_1252_1_955 (ec53842_1252_1_18904 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 316912650057057350099293700140) ec53842_1252_1_767 (ec53842_1252_1_14550 ι ec_h0 C c d) (Nat.add ec53842_1252_1_2960 ec53842_1252_1_3551) ec53842_1252_1_955 (ec53842_1252_1_18904 ι ec_h0 C c d) (Nat.mul (nat_lit 39614081257132168762411712512) ec53842_1252_1_1168) (Nat.mul (nat_lit 5) ec53842_1252_1_1949) (ec53842_1252_1_18905 ι ec_h0 C c d ec53842_1252_1_576 ec53842_1252_1_1168 (nat_lit 39614081257132168762411712512) (ec53842_1252_1_18892 ι ec_h0 C c d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350099293700140)) (ec53842_1252_1_18891 ι ec_h0 C c d))) (ec53842_1252_1_18864 ι ec_h0 C c d (ec53842_1252_1_18879 ι ec_h0 C c d) ec53842_1252_1_1949 (nat_lit 5) (ec53842_1252_1_18873 ι ec_h0 C c d ec53842_1252_1_360 (ec53842_1252_1_18879 ι ec_h0 C c d) (ec53842_1252_1_18899 ι ec_h0 C c d) (ec53842_1252_1_18906 ι ec_h0 C c d))) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_18895 ι ec_h0 C c d) ec53842_1252_1_2960 ec53842_1252_1_3551 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_18895 ι ec_h0 C c d) ec53842_1252_1_879 (ec53842_1252_1_18901 ι ec_h0 C c d) ec53842_1252_1_1731 ec53842_1252_1_1551 (ec53842_1252_1_18864 ι ec_h0 C c d ec53842_1252_1_576 ec53842_1252_1_1292 (nat_lit 79228162514264337524823425024) (ec53842_1252_1_18873 ι ec_h0 C c d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350099293700140)) (ec53842_1252_1_18891 ι ec_h0 C c d))) (ec53842_1252_1_18892 ι ec_h0 C c d ec53842_1252_1_110 (ec53842_1252_1_18901 ι ec_h0 C c d) ec53842_1252_1_1661 (ec53842_1252_1_18888 ι ec_h0 C c d)) (ec53842_1252_1_1249 (ec53842_1252_1_18868 ι ec_h0 C c d) (ec53842_1252_1_18901 ι ec_h0 C c d) (ec53842_1252_1_1249 (ec53842_1252_1_11852 s) (ec53842_1252_1_18868 ι ec_h0 C c d) (ec53842_1252_1_1249 (ec53842_1252_1_18817 k d) (ec53842_1252_1_11852 s) (ec53842_1252_1_1249 (ec53842_1252_1_18830 k d) (ec53842_1252_1_18817 k d) (ec53842_1252_1_1249 (ec53842_1252_1_18819 k d) (ec53842_1252_1_18830 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 316912650057057350099298156548) ec53842_1252_1_818 (ec53842_1252_1_13767 k d) (Nat.add ec53842_1252_1_3579 ec53842_1252_1_4610) ec53842_1252_1_879 (ec53842_1252_1_18819 k d) (Nat.mul (nat_lit 79228162514264337524823425024) ec53842_1252_1_1063) (ec53842_1252_1_1000 ec53842_1252_1_167) (ec53842_1252_1_18808 k d (nat_lit 79228162514264337524823425024) (ec53842_1252_1_18828 k d)) (ec53842_1252_1_18822 k d ec53842_1252_1_167 (ec53842_1252_1_18819 k d) ec53842_1252_1_1476 (ec53842_1252_1_18821 k d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_18816 k d) ec53842_1252_1_3579 ec53842_1252_1_4610 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_18816 k d) ec53842_1252_1_3272 Bool.true (nat_lit 65535) (ec53842_1252_1_18825 k d ec53842_1252_1_893 (ec53842_1252_1_18797 k d) ec53842_1252_1_1418 ec53842_1252_1_1976 (ec53842_1252_1_18814 k d ec53842_1252_1_576 ec53842_1252_1_1008 (nat_lit 1208925819614629173657600) (ec53842_1252_1_18822 k d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350099298156548)) (ec53842_1252_1_15308 k d))) (ec53842_1252_1_18811 k d ec53842_1252_1_443 (ec53842_1252_1_18797 k d) (ec53842_1252_1_18835 k d) (ec53842_1252_1_18818 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4835703278458516694630412) ec53842_1252_1_1234 (ec53842_1252_1_13966 k d) (Nat.add ec53842_1252_1_3499 ec53842_1252_1_6631) ec53842_1252_1_893 (ec53842_1252_1_18797 k d) (Nat.mul (nat_lit 1208925819614629173657600) ec53842_1252_1_1370) (ec53842_1252_1_1337 ec53842_1252_1_485) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_18794 k d) ec53842_1252_1_576 ec53842_1252_1_1370 (nat_lit 1208925819614629173657600) (ec53842_1252_1_18800 k d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630412)) (ec53842_1252_1_18824 k d))) (ec53842_1252_1_18799 k d ec53842_1252_1_485 (ec53842_1252_1_18797 k d) (ec53842_1252_1_12388 k) (ec53842_1252_1_18827 k d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_18813 k d ec53842_1252_1_3499 ec53842_1252_1_6631 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_18794 k d) ec53842_1252_1_893 (ec53842_1252_1_11842 k) ec53842_1252_1_1957 ec53842_1252_1_2084 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_18794 k d) ec53842_1252_1_576 ec53842_1252_1_1388 (nat_lit 1208925819614629173657600) (ec53842_1252_1_18799 k d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630412)) (ec53842_1252_1_18824 k d))) (ec53842_1252_1_18800 k d ec53842_1252_1_166 (ec53842_1252_1_11842 k) ec53842_1252_1_1579 (ec53842_1252_1_18834 k d)) (ec53842_1252_1_1261 (ec53842_1252_1_12933 k) ec53842_1252_1_6654 ec53842_1252_1_893 (ec53842_1252_1_11842 k) ec53842_1252_1_1718 ec53842_1252_1_1642 (ec53842_1252_1_13276 k (nat_lit 1208925819614629173657600) (ec53842_1252_1_14955 k)) (ec53842_1252_1_13085 k ec53842_1252_1_231 (ec53842_1252_1_11842 k) ec53842_1252_1_1415 (ec53842_1252_1_14207 k)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13071 k) ec53842_1252_1_3594 ec53842_1252_1_4664 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13071 k) ec53842_1252_1_3316 Bool.true (nat_lit 65535) (ec53842_1252_1_13154 k ec53842_1252_1_945 (ec53842_1252_1_12130 k) ec53842_1252_1_1706 ec53842_1252_1_1869 (ec53842_1252_1_13145 k ec53842_1252_1_576 ec53842_1252_1_1053 (nat_lit 18446744073709551616) (ec53842_1252_1_13085 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec53842_1252_1_14692 k))) (ec53842_1252_1_13037 k ec53842_1252_1_404 (ec53842_1252_1_12130 k) (ec53842_1252_1_12084 k) (ec53842_1252_1_13052 k)) (ec53842_1252_1_18926 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_13154 k (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) ec53842_1252_1_2335 ec53842_1252_1_2939 (ec53842_1252_1_13145 k (ec53842_1252_1_12130 k) ec53842_1252_1_1901 (nat_lit 65536) (ec53842_1252_1_13085 k ec53842_1252_1_404 (ec53842_1252_1_12130 k) (ec53842_1252_1_12084 k) (ec53842_1252_1_13052 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13071 k) (ec53842_1252_1_11842 k) ec53842_1252_1_965 ec53842_1252_1_1490 ec53842_1252_1_1557 (ec53842_1252_1_13037 k ec53842_1252_1_231 (ec53842_1252_1_11842 k) ec53842_1252_1_1415 (ec53842_1252_1_14207 k)) (ec53842_1252_1_13276 k (nat_lit 1048576) (ec53842_1252_1_14955 k))) (ec53842_1252_1_18928 ι ec_h0 C c S k genericMarker))))) (ec53842_1252_1_18813 k d ec53842_1252_1_2709 ec53842_1252_1_5250 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_18794 k d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12446 d) (nat_lit 0) ec53842_1252_1_2519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_18794 k d)) (ec53842_1252_1_18800 k d ec53842_1252_1_700 (ec53842_1252_1_12446 d) (ec53842_1252_1_18801 k d) (ec53842_1252_1_18806 k d)) (ec53842_1252_1_1321 (ec53842_1252_1_12446 d) ec53842_1252_1_1806 (ec53842_1252_1_16387 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_18794 k d) (ec53842_1252_1_18795 k d) (ec53842_1252_1_18797 k d) ec53842_1252_1_3939 ec53842_1252_1_2293 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_18794 k d) (ec53842_1252_1_11842 k) (ec53842_1252_1_12446 d) ec53842_1252_1_1836 ec53842_1252_1_2372 (ec53842_1252_1_18799 k d ec53842_1252_1_166 (ec53842_1252_1_11842 k) ec53842_1252_1_1579 (ec53842_1252_1_18834 k d)) (ec53842_1252_1_18799 k d ec53842_1252_1_700 (ec53842_1252_1_12446 d) (ec53842_1252_1_18801 k d) (ec53842_1252_1_18806 k d))) (ec53842_1252_1_18800 k d ec53842_1252_1_485 (ec53842_1252_1_18797 k d) (ec53842_1252_1_12388 k) (ec53842_1252_1_18827 k d)) (ec53842_1252_1_18956 ι ec_h0 C c S k genericMarker d))))))) (ec53842_1252_1_18825 k d (ec53842_1252_1_12973 k d) (ec53842_1252_1_12724 k d) ec53842_1252_1_2239 ec53842_1252_1_3089 (ec53842_1252_1_18814 k d (ec53842_1252_1_18797 k d) ec53842_1252_1_2046 (nat_lit 65536) (ec53842_1252_1_18822 k d ec53842_1252_1_443 (ec53842_1252_1_18797 k d) (ec53842_1252_1_18835 k d) (ec53842_1252_1_18818 k d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_18816 k d) (ec53842_1252_1_18819 k d) ec53842_1252_1_965 ec53842_1252_1_1629 ec53842_1252_1_1736 (ec53842_1252_1_18811 k d ec53842_1252_1_167 (ec53842_1252_1_18819 k d) ec53842_1252_1_1476 (ec53842_1252_1_18821 k d)) (ec53842_1252_1_18808 k d (nat_lit 1048576) (ec53842_1252_1_18828 k d))) (ec53842_1252_1_16163 k d)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_18830 k d) (ec53842_1252_1_18819 k d) (ec53842_1252_1_12473 k d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_18817 k d) (ec53842_1252_1_18830 k d) (ec53842_1252_1_13404 k d))) (ec53842_1252_1_18852 k d s hs)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 (ec53842_1252_1_11852 s) (ec53842_1252_1_18868 ι ec_h0 C c d) (ec53842_1252_1_18958 ι ec_h0 C c k d s hs h))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_1252_1_18868 ι ec_h0 C c d) (ec53842_1252_1_18901 ι ec_h0 C c d) (ec53842_1252_1_14814 ι ec_h0 C c d)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_18895 ι ec_h0 C c d) (ec53842_1252_1_18901 ι ec_h0 C c d) (ec53842_1252_1_13672 ι ec_h0 C c d) ec53842_1252_1_1446 ec53842_1252_1_2269 (ec53842_1252_1_18873 ι ec_h0 C c d ec53842_1252_1_110 (ec53842_1252_1_18901 ι ec_h0 C c d) ec53842_1252_1_1661 (ec53842_1252_1_18888 ι ec_h0 C c d)) (ec53842_1252_1_18905 ι ec_h0 C c d (ec53842_1252_1_18879 ι ec_h0 C c d) ec53842_1252_1_2014 (nat_lit 10) (ec53842_1252_1_18892 ι ec_h0 C c d ec53842_1252_1_360 (ec53842_1252_1_18879 ι ec_h0 C c d) (ec53842_1252_1_18899 ι ec_h0 C c d) (ec53842_1252_1_18906 ι ec_h0 C c d))) (ec53842_1252_1_13838 ι ec_h0 C c d)))

private theorem ec53842_1252_1_18965 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850048) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850048) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850048) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_371 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18851 ι ec_h0 d

private theorem ec53842_1252_1_18969 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) ec53842_1252_1_39 ec53842_1252_1_1627 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18848 ι ec_h0 d

private theorem ec53842_1252_1_18970 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18840 ι ec_h0 d

private theorem ec53842_1252_1_18971 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11760 ι ec_h0) → @LE.le Real Real.instLE (ec53842_1252_1_12129 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11760 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12129 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11760 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12129 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11760 ι ec_h0) → @LE.le Real Real.instLE (ec53842_1252_1_11760 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12129 d) → @LE.le Real Real.instLE (ec53842_1252_1_12129 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11760 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12129 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_12129 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11760 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12129 d))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18850 ι ec_h0 d

private theorem ec53842_1252_1_18972 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850048) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850048) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850048) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_371 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18845 ι ec_h0 d

private theorem ec53842_1252_1_18975 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13421 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13421 ι ec_h0 d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13421 ι ec_h0 d) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_18838 ι ec_h0 d

private theorem ec53842_1252_1_18979 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) (Nat.mul (Nat.succ n) k) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18863 ι ec_h0 C c d

private theorem ec53842_1252_1_18980 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) ec53842_1252_1_159 (ec53842_1252_1_12948 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18903 ι ec_h0 C c d

private theorem ec53842_1252_1_18982 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18887 ι ec_h0 C c d

private theorem ec53842_1252_1_18984 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18874 ι ec_h0 C c d

private theorem ec53842_1252_1_18987 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18882 ι ec_h0 C c d

private theorem ec53842_1252_1_18988 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14326 ι ec_h0 C c d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18909 ι ec_h0 C c d

private theorem ec53842_1252_1_18989 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14457 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14457 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18861 ι ec_h0 C c d

private theorem ec53842_1252_1_18990 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_471 ec53842_1252_1_4433 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18907 ι ec_h0 C c d

private theorem ec53842_1252_1_18991 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1209 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18859 ι ec_h0 C c d

private theorem ec53842_1252_1_18992 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_731 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18908 ι ec_h0 C c d

private theorem ec53842_1252_1_18993 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)) (ec53842_1252_1_13535 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_731 ec53842_1252_1_468) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18894 ι ec_h0 C c d

private theorem ec53842_1252_1_18994 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) ec53842_1252_1_468 (ec53842_1252_1_13675 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18890 ι ec_h0 C c d

private theorem ec53842_1252_1_18995 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) ec53842_1252_1_686 (ec53842_1252_1_13788 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18867 ι ec_h0 C c d

private theorem ec53842_1252_1_18996 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_731 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18878 ι ec_h0 C c d

private theorem ec53842_1252_1_18999 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1209 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18858 ι ec_h0 C c d

private theorem ec53842_1252_1_19000 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14326 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18883 ι ec_h0 C c d

private theorem ec53842_1252_1_19001 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456325028528675049646850108) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456325028528675049646850108) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456325028528675049646850108) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1209 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18857 ι ec_h0 C c d

private theorem ec53842_1252_1_19002 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18912 ι ec_h0 C c k d

private theorem ec53842_1252_1_19003 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.mul (Nat.succ n) k_1) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18913 ι ec_h0 C c k d

private theorem ec53842_1252_1_19004 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3034 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18911 ι ec_h0 C c k d

private theorem ec53842_1252_1_19005 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 332306998941393264965510945419558916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 332306998941393264965510945419558916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 332306998941393264965510945419558916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3034 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18914 ι ec_h0 C c k d

private theorem ec53842_1252_1_19006 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_1618 (ec53842_1252_1_14125 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18919 ι ec_h0 C c k d

private theorem ec53842_1252_1_19007 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d)) ec53842_1252_1_2752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3034 ec53842_1252_1_661) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18920 ι ec_h0 C c k d

private theorem ec53842_1252_1_19008 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) ec53842_1252_1_375 (ec53842_1252_1_13194 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18916 ι ec_h0 C c k d

private theorem ec53842_1252_1_19009 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) ec53842_1252_1_2752 ec53842_1252_1_3825 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2752) (Nat.mul n ec53842_1252_1_3825) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18910 ι ec_h0 C c k d

private theorem ec53842_1252_1_19010 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15167 ι ec_h0 C c k d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18918 ι ec_h0 C c k d

private theorem ec53842_1252_1_19011 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15167 ι ec_h0 C c k d) (Nat.add k_1 l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d : Nat) ↦ ec53842_1252_1_18915 ι ec_h0 C c k d

private theorem ec53842_1252_1_19012 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18941 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19014 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18932 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19015 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4402 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18945 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19016 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15692 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18936 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19017 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15692 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18938 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19018 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3486039150627630854304923914368) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3486039150627630854304923914368) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3486039150627630854304923914368) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4402 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18923 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19019 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_1252_1_18902 ι ec_h0 C c d) (ec53842_1252_1_18856 ι ec_h0 C c d) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec53842_1252_1_18966 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_1252_1_18902 ι ec_h0 C c d) (ec53842_1252_1_18856 ι ec_h0 C c d)) ↦ ec53842_1252_1_18862 ι ec_h0 C c d (ec53842_1252_1_18966 ι ec_h0 d) (ec53842_1252_1_18880 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 24) ec53842_1252_1_731 (ec53842_1252_1_14377 ι ec_h0 C c d) (Nat.add ec53842_1252_1_4491 ec53842_1252_1_3313) (ec53842_1252_1_18998 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_18966 ι ec_h0 d)) ec53842_1252_1_1919 (Nat.mul (nat_lit 2) ec53842_1252_1_1454) (ec53842_1252_1_18993 ι ec_h0 C c d) (ec53842_1252_1_18989 ι ec_h0 C c d (ec53842_1252_1_18966 ι ec_h0 d) ec53842_1252_1_1454 (nat_lit 2) (ec53842_1252_1_18992 ι ec_h0 C c d ec53842_1252_1_159 (ec53842_1252_1_18966 ι ec_h0 d) (ec53842_1252_1_18986 ι ec_h0 C c d) (ec53842_1252_1_18994 ι ec_h0 C c d))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_18997 ι ec_h0 C c d) ec53842_1252_1_4491 ec53842_1252_1_3313 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_18997 ι ec_h0 C c d) ec53842_1252_1_4176 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_18997 ι ec_h0 C c d) (ec53842_1252_1_18998 ι ec_h0 C c d) (ec53842_1252_1_13558 ι ec_h0 C c d) ec53842_1252_1_2020 ec53842_1252_1_2764 (ec53842_1252_1_18992 ι ec_h0 C c d ec53842_1252_1_468 (ec53842_1252_1_18998 ι ec_h0 C c d) (ec53842_1252_1_13675 ι ec_h0 C c d) (ec53842_1252_1_14465 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_18997 ι ec_h0 C c d) (ec53842_1252_1_18978 ι ec_h0 C c d) (ec53842_1252_1_18966 ι ec_h0 d) ec53842_1252_1_1294 ec53842_1252_1_1727 (ec53842_1252_1_18996 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_18978 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec53842_1252_1_18980 ι ec_h0 C c d)) (ec53842_1252_1_18996 ι ec_h0 C c d ec53842_1252_1_159 (ec53842_1252_1_18966 ι ec_h0 d) (ec53842_1252_1_18986 ι ec_h0 C c d) (ec53842_1252_1_18994 ι ec_h0 C c d))) (ec53842_1252_1_13474 ι ec_h0 C c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_18997 ι ec_h0 C c d) (ec53842_1252_1_18902 ι ec_h0 C c d) (ec53842_1252_1_18998 ι ec_h0 C c d) ec53842_1252_1_1653 ec53842_1252_1_1919 (ec53842_1252_1_18989 ι ec_h0 C c d (ec53842_1252_1_18978 ι ec_h0 C c d) ec53842_1252_1_1289 (nat_lit 2) (ec53842_1252_1_18992 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_18978 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec53842_1252_1_18980 ι ec_h0 C c d))) (ec53842_1252_1_18993 ι ec_h0 C c d) h)))

private theorem ec53842_1252_1_19020 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_1252_1_18902 ι ec_h0 C c d) (ec53842_1252_1_18856 ι ec_h0 C c d) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_18963 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s)) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_1252_1_18902 ι ec_h0 C c d) (ec53842_1252_1_18856 ι ec_h0 C c d)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_18976 ι ec_h0 d) (ec53842_1252_1_18963 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_18964 ι ec_h0 d) (ec53842_1252_1_18976 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_18974 ι ec_h0 d) (ec53842_1252_1_18964 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 158456325028528675049646850048) ec53842_1252_1_371 (ec53842_1252_1_13248 ι ec_h0 d) (Nat.add ec53842_1252_1_2829 ec53842_1252_1_1825) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_18974 ι ec_h0 d) (nat_lit 0) (ec53842_1252_1_604 ec53842_1252_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_18968 ι ec_h0 d)) (ec53842_1252_1_18972 ι ec_h0 d ec53842_1252_1_39 (ec53842_1252_1_18974 ι ec_h0 d) ec53842_1252_1_1627 (ec53842_1252_1_18970 ι ec_h0 d)) (nat_lit 4) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_18968 ι ec_h0 d) ec53842_1252_1_2829 ec53842_1252_1_1825 Bool.true Bool.true (ec53842_1252_1_18975 ι ec_h0 d ec53842_1252_1_895 (ec53842_1252_1_18973 ι ec_h0 d) ec53842_1252_1_1084 ec53842_1252_1_1588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_18968 ι ec_h0 d) ec53842_1252_1_576 ec53842_1252_1_781 (nat_lit 39614081257132168762411712507) (ec53842_1252_1_18972 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850048)) (ec53842_1252_1_18969 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_18968 ι ec_h0 d) (ec53842_1252_1_18974 ι ec_h0 d) ec53842_1252_1_1132 (nat_lit 5) (ec53842_1252_1_18965 ι ec_h0 d ec53842_1252_1_39 (ec53842_1252_1_18974 ι ec_h0 d) ec53842_1252_1_1627 (ec53842_1252_1_18970 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 158456325028528675049646850108) ec53842_1252_1_1209 (ec53842_1252_1_14257 ι ec_h0 C c d) (Nat.add ec53842_1252_1_3577 ec53842_1252_1_7517) ec53842_1252_1_895 (ec53842_1252_1_18973 ι ec_h0 d) (Nat.mul (nat_lit 39614081257132168762411712507) ec53842_1252_1_1505) (Nat.mul (nat_lit 5) ec53842_1252_1_2385) (ec53842_1252_1_19000 ι ec_h0 C c d ec53842_1252_1_576 ec53842_1252_1_1505 (nat_lit 39614081257132168762411712507) (ec53842_1252_1_18999 ι ec_h0 C c d)) (ec53842_1252_1_18987 ι ec_h0 C c d (ec53842_1252_1_18974 ι ec_h0 d) ec53842_1252_1_2385 (nat_lit 5) (ec53842_1252_1_19001 ι ec_h0 C c d ec53842_1252_1_686 (ec53842_1252_1_18974 ι ec_h0 d) (ec53842_1252_1_18985 ι ec_h0 C c d) (ec53842_1252_1_18984 ι ec_h0 C c d))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_18982 ι ec_h0 C c d ec53842_1252_1_3577 ec53842_1252_1_7517 Bool.false Bool.true (ec53842_1252_1_18979 ι ec_h0 C c d ec53842_1252_1_3294 Bool.false (nat_lit 4) (ec53842_1252_1_18988 ι ec_h0 C c d ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_2053 ec53842_1252_1_1505 (ec53842_1252_1_19001 ι ec_h0 C c d ec53842_1252_1_94 ec53842_1252_1_2752 ec53842_1252_1_1409 (ec53842_1252_1_18990 ι ec_h0 C c d)) (ec53842_1252_1_18999 ι ec_h0 C c d) ec53842_1252_1_6147)) (ec53842_1252_1_18982 ι ec_h0 C c d ec53842_1252_1_3948 ec53842_1252_1_5623 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_18983 ι ec_h0 C c d) ec53842_1252_1_955 (ec53842_1252_1_18904 ι ec_h0 C c d) ec53842_1252_1_2094 ec53842_1252_1_2476 (ec53842_1252_1_18987 ι ec_h0 C c d ec53842_1252_1_576 ec53842_1252_1_1525 (nat_lit 39614081257132168762411712512) (ec53842_1252_1_19001 ι ec_h0 C c d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850108)) (ec53842_1252_1_15787 ι ec_h0 C c d))) (ec53842_1252_1_19000 ι ec_h0 C c d (ec53842_1252_1_18981 ι ec_h0 C c d) ec53842_1252_1_2326 (nat_lit 5) (ec53842_1252_1_18991 ι ec_h0 C c d ec53842_1252_1_471 (ec53842_1252_1_18981 ι ec_h0 C c d) ec53842_1252_1_4433 (ec53842_1252_1_18995 ι ec_h0 C c d))) (ec53842_1252_1_18959 ι ec_h0 C c S k genericMarker d s hs h)) (ec53842_1252_1_18979 ι ec_h0 C c d ec53842_1252_1_5399 Bool.false (nat_lit 4) (ec53842_1252_1_18988 ι ec_h0 C c d (ec53842_1252_1_18981 ι ec_h0 C c d) (ec53842_1252_1_13150 ι ec_h0 d) ec53842_1252_1_2277 ec53842_1252_1_4028 (ec53842_1252_1_19001 ι ec_h0 C c d ec53842_1252_1_471 (ec53842_1252_1_18981 ι ec_h0 C c d) ec53842_1252_1_4433 (ec53842_1252_1_18995 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_18983 ι ec_h0 C c d) (ec53842_1252_1_18974 ι ec_h0 d) ec53842_1252_1_3021 ec53842_1252_1_2374 ec53842_1252_1_2292 (ec53842_1252_1_18991 ι ec_h0 C c d ec53842_1252_1_686 (ec53842_1252_1_18974 ι ec_h0 d) (ec53842_1252_1_18985 ι ec_h0 C c d) (ec53842_1252_1_18984 ι ec_h0 C c d)) (ec53842_1252_1_19000 ι ec_h0 C c d ec53842_1252_1_2752 ec53842_1252_1_2072 (nat_lit 1) (ec53842_1252_1_18991 ι ec_h0 C c d ec53842_1252_1_94 ec53842_1252_1_2752 ec53842_1252_1_1409 (ec53842_1252_1_18990 ι ec_h0 C c d)))) (ec53842_1252_1_19019 ι ec_h0 C c d h_1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_18968 ι ec_h0 d) ec53842_1252_1_1159 Bool.true (nat_lit 39614081257132168762411712506) (ec53842_1252_1_18975 ι ec_h0 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_18968 ι ec_h0 d)) (ec53842_1252_1_18965 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456325028528675049646850048)) (ec53842_1252_1_18969 ι ec_h0 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))) (ec53842_1252_1_15065 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_1252_1_18964 ι ec_h0 d) (ec53842_1252_1_18976 ι ec_h0 d) (ec53842_1252_1_13650 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_1252_1_18976 ι ec_h0 d) (ec53842_1252_1_18963 ι ec_h0 d) (ec53842_1252_1_12690 ι ec_h0 d))

private theorem ec53842_1252_1_19021 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_1252_1_18902 ι ec_h0 C c d) (ec53842_1252_1_18856 ι ec_h0 C c d) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12129 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s)) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_1252_1_18902 ι ec_h0 C c d) (ec53842_1252_1_18856 ι ec_h0 C c d)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12129 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12129 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_1252_1_18963 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec53842_1252_1_18971 ι ec_h0 d).1 (ec53842_1252_1_11775 ι ec_h0)) (ec53842_1252_1_19020 ι ec_h0 C c S k genericMarker d s hs h h_1))

private theorem ec53842_1252_1_19025_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_1252_1_18902 ι ec_h0 C c d) (ec53842_1252_1_18856 ι ec_h0 C c d) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s)) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_1252_1_18902 ι ec_h0 C c d) (ec53842_1252_1_18856 ι ec_h0 C c d)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 332306998941393264965510945419558916) ec53842_1252_1_3034 (ec53842_1252_1_15142 ι ec_h0 C c k d) (Nat.add ec53842_1252_1_10990 ec53842_1252_1_11393) (ec53842_1252_1_17176 ι ec_h0 C c S k genericMarker d (ec53842_1252_1_16873 ι ec_h0 C c S k genericMarker d (ec53842_1252_1_19011 ι ec_h0 C c k d ec53842_1252_1_7951 ec53842_1252_1_10362 Bool.false Bool.false (ec53842_1252_1_19003 ι ec_h0 C c k d ec53842_1252_1_7867 Bool.false (nat_lit 68719476735) (ec53842_1252_1_15175 ι ec_h0 C c k d (ec53842_1252_1_18967 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_18961 ι ec_h0) (ec53842_1252_1_12354 d)) ec53842_1252_1_3436 ec53842_1252_1_6345 (ec53842_1252_1_19004 ι ec_h0 C c k d ec53842_1252_1_99 (ec53842_1252_1_18967 ι ec_h0 d) ec53842_1252_1_1674 (ec53842_1252_1_19008 ι ec_h0 C c k d)) (ec53842_1252_1_19002 ι ec_h0 C c k d (ec53842_1252_1_18961 ι ec_h0) (ec53842_1252_1_12354 d) ec53842_1252_1_3609 ec53842_1252_1_4095 (ec53842_1252_1_19005 ι ec_h0 C c k d ec53842_1252_1_375 (ec53842_1252_1_18961 ι ec_h0) (ec53842_1252_1_13194 ι ec_h0 d) (ec53842_1252_1_16418 ι ec_h0 C c k d)) (ec53842_1252_1_19005 ι ec_h0 C c k d ec53842_1252_1_1058 (ec53842_1252_1_12354 d) (ec53842_1252_1_18962 ι ec_h0 d) (ec53842_1252_1_19006 ι ec_h0 C c k d))) ((ec53842_1252_1_18971 ι ec_h0 d).2.2.2.2.2.1 (ec53842_1252_1_19020 ι ec_h0 C c S k genericMarker d s hs h h_1)))) (ec53842_1252_1_19011 ι ec_h0 C c k d ec53842_1252_1_8661 ec53842_1252_1_8444 Bool.false Bool.false (ec53842_1252_1_19003 ι ec_h0 C c k d ec53842_1252_1_8581 Bool.false (nat_lit 68719476735) (ec53842_1252_1_19010 ι ec_h0 C c k d (ec53842_1252_1_12354 d) (ec53842_1252_1_12480 d ec53842_1252_1_3021) ec53842_1252_1_4109 ec53842_1252_1_7284 (ec53842_1252_1_19004 ι ec_h0 C c k d ec53842_1252_1_1058 (ec53842_1252_1_12354 d) (ec53842_1252_1_18962 ι ec_h0 d) (ec53842_1252_1_19006 ι ec_h0 C c k d)) (ec53842_1252_1_19002 ι ec_h0 C c k d (ec53842_1252_1_12446 d) ec53842_1252_1_3021 ec53842_1252_1_5138 ec53842_1252_1_4139 (ec53842_1252_1_19005 ι ec_h0 C c k d ec53842_1252_1_2800 (ec53842_1252_1_12446 d) (ec53842_1252_1_14987 ι ec_h0 C c k d) (ec53842_1252_1_15171 ι ec_h0 C c k d)) (ec53842_1252_1_19009 ι ec_h0 C c k d (nat_lit 1) (ec53842_1252_1_19007 ι ec_h0 C c k d))) (ec53842_1252_1_627 (ec53842_1252_1_12129 d) (ec53842_1252_1_12212 d) (ec53842_1252_1_19021 ι ec_h0 C c S k genericMarker d s hs h h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 24) ec53842_1252_1_1533 (ec53842_1252_1_13651 d) (Nat.add ec53842_1252_1_5796 ec53842_1252_1_8602) (ec53842_1252_1_12129 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_12212 d)) (ec53842_1252_1_1826 ec53842_1252_1_159) (Nat.mul (nat_lit 2) ec53842_1252_1_2807) (ec53842_1252_1_13799 d ec53842_1252_1_159 (ec53842_1252_1_12129 d) (ec53842_1252_1_12242 d) (ec53842_1252_1_15472 d)) (ec53842_1252_1_13854 d (ec53842_1252_1_12212 d) ec53842_1252_1_2807 (nat_lit 2) (ec53842_1252_1_13815 d ec53842_1252_1_1033 (ec53842_1252_1_12212 d) (ec53842_1252_1_13317 d) (ec53842_1252_1_13821 d))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_1252_1_13865 d ec53842_1252_1_5796 ec53842_1252_1_8602 Bool.false Bool.true (ec53842_1252_1_13865 d ec53842_1252_1_4238 ec53842_1252_1_2684 Bool.false Bool.false (ec53842_1252_1_13862 d (ec53842_1252_1_11906 d) (ec53842_1252_1_12212 d) ec53842_1252_1_2039 ec53842_1252_1_2815 (ec53842_1252_1_13815 d (nat_lit 1) (ec53842_1252_1_11906 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec53842_1252_1_15650 d)) (ec53842_1252_1_14983 d) (ec53842_1252_1_12262 d (ec53842_1252_1_19022_s841 ι ec_h0 C c S k genericMarker d s hs h h_1) (ec53842_1252_1_16129 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_13802 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_2443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13802 d)) (ec53842_1252_1_13799 d ec53842_1252_1_468 ec53842_1252_1_859 (ec53842_1252_1_13008 d) (ec53842_1252_1_15311 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true))) (ec53842_1252_1_13865 d ec53842_1252_1_6204 ec53842_1252_1_5495 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13802 d) ec53842_1252_1_3982 (ec53842_1252_1_12212 d) ec53842_1252_1_4576 ec53842_1252_1_2815 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_13802 d) ec53842_1252_1_859 ec53842_1252_1_3021 ec53842_1252_1_2459 ec53842_1252_1_2899 (ec53842_1252_1_13815 d ec53842_1252_1_468 ec53842_1252_1_859 (ec53842_1252_1_13008 d) (ec53842_1252_1_15311 d)) (ec53842_1252_1_13854 d ec53842_1252_1_2752 ec53842_1252_1_2694 (nat_lit 1) (ec53842_1252_1_13815 d ec53842_1252_1_731 ec53842_1252_1_2752 (ec53842_1252_1_13200 d) (ec53842_1252_1_14992 d)))) (ec53842_1252_1_14983 d) (ec53842_1252_1_19024_s841 ι ec_h0 C c S k genericMarker d s hs h h_1)) (ec53842_1252_1_13862 d (ec53842_1252_1_12129 d) (ec53842_1252_1_12162 d) ec53842_1252_1_2324 ec53842_1252_1_4210 (ec53842_1252_1_13815 d ec53842_1252_1_159 (ec53842_1252_1_12129 d) (ec53842_1252_1_12242 d) (ec53842_1252_1_15472 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13802 d) (ec53842_1252_1_11906 d) ec53842_1252_1_3021 ec53842_1252_1_2007 ec53842_1252_1_2860 (ec53842_1252_1_13799 d (nat_lit 1) (ec53842_1252_1_11906 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec53842_1252_1_15650 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13802 d) ec53842_1252_1_2752 ec53842_1252_1_2633 (nat_lit 1) (ec53842_1252_1_13799 d ec53842_1252_1_731 ec53842_1252_1_2752 (ec53842_1252_1_13200 d) (ec53842_1252_1_14992 d)))) (ec53842_1252_1_627 (ec53842_1252_1_11887 d) (ec53842_1252_1_239 d) (ec53842_1252_1_16072 d) (ec53842_1252_1_1266 (ec53842_1252_1_12549 d) ec53842_1252_1_6143 (ec53842_1252_1_11887 d) (ec53842_1252_1_11869 d) ec53842_1252_1_1447 ec53842_1252_1_2251 (ec53842_1252_1_12589 d ec53842_1252_1_69 (ec53842_1252_1_11887 d) ec53842_1252_1_2062 (ec53842_1252_1_13878 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12637 d) (ec53842_1252_1_239 d) ec53842_1252_1_1893 (nat_lit 2) (ec53842_1252_1_12586 d ec53842_1252_1_464 (ec53842_1252_1_239 d) (ec53842_1252_1_12191 d) (ec53842_1252_1_12601 d))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12637 d) ec53842_1252_1_4244 ec53842_1252_1_3040 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_12637 d) (ec53842_1252_1_11887 d) (ec53842_1252_1_11922 d) ec53842_1252_1_1652 ec53842_1252_1_3087 (ec53842_1252_1_12586 d ec53842_1252_1_69 (ec53842_1252_1_11887 d) ec53842_1252_1_2062 (ec53842_1252_1_13878 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_12637 d) (ec53842_1252_1_239 d) ec53842_1252_1_927 ec53842_1252_1_1983 ec53842_1252_1_1230 (ec53842_1252_1_13888 d) (ec53842_1252_1_12589 d (nat_lit 1) ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_14284 d))) (ec53842_1252_1_11794 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12637 d) ec53842_1252_1_927 (ec53842_1252_1_239 d) ec53842_1252_1_1231 ec53842_1252_1_1983 (ec53842_1252_1_12586 d (nat_lit 1) ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_14284 d)) (ec53842_1252_1_13888 d) (ec53842_1252_1_2299 (ec53842_1252_1_239 d) ec53842_1252_1_4609 (ec53842_1252_1_19023_s841 ι ec_h0 C c S k genericMarker d s hs h h_1))))))))))))) (ec53842_1252_1_19003 ι ec_h0 C c k d ec53842_1252_1_8330 Bool.false (nat_lit 68719476735) (ec53842_1252_1_19010 ι ec_h0 C c k d (ec53842_1252_1_18960 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_18967 ι ec_h0 d) ec53842_1252_1_2940) ec53842_1252_1_4959 ec53842_1252_1_6280 (ec53842_1252_1_19004 ι ec_h0 C c k d ec53842_1252_1_2631 (ec53842_1252_1_18960 k d) (ec53842_1252_1_14748 ι ec_h0 C c k d) (ec53842_1252_1_15876 ι ec_h0 C c k d)) (ec53842_1252_1_19002 ι ec_h0 C c k d (ec53842_1252_1_18967 ι ec_h0 d) ec53842_1252_1_2940 ec53842_1252_1_3550 ec53842_1252_1_4063 (ec53842_1252_1_19005 ι ec_h0 C c k d ec53842_1252_1_99 (ec53842_1252_1_18967 ι ec_h0 d) ec53842_1252_1_1674 (ec53842_1252_1_19008 ι ec_h0 C c k d)) (ec53842_1252_1_19009 ι ec_h0 C c k d (nat_lit 5) (ec53842_1252_1_19007 ι ec_h0 C c k d))) (ec53842_1252_1_18812 k d (ec53842_1252_1_18963 ι ec_h0 d) (ec53842_1252_1_18957 ι ec_h0 C c S k genericMarker d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 3486039150627630854304923914368) ec53842_1252_1_4402 (ec53842_1252_1_15671 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11509 ec53842_1252_1_11564) (ec53842_1252_1_18819 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec53842_1252_1_18963 ι ec_h0 d)) ec53842_1252_1_6273 (Nat.mul (nat_lit 32) ec53842_1252_1_6513) (ec53842_1252_1_16573 ι ec_h0 C c k d s) (ec53842_1252_1_15705 ι ec_h0 C c k d s (ec53842_1252_1_18963 ι ec_h0 d) ec53842_1252_1_6513 (nat_lit 32) (ec53842_1252_1_19015 ι ec_h0 C c k d s ec53842_1252_1_3394 (ec53842_1252_1_18963 ι ec_h0 d) (ec53842_1252_1_15313 ι ec_h0 C c k d s) (ec53842_1252_1_16492 ι ec_h0 C c k d s))) (nat_lit 4) (@Eq.refl Bool Bool.true) Bool.true (ec53842_1252_1_18638 ι ec_h0 C c k d s (ec53842_1252_1_19014 ι ec_h0 C c k d s ec53842_1252_1_11219 ec53842_1252_1_11460 Bool.true Bool.true (ec53842_1252_1_17924 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_16947 ι ec_h0 C c k d s hs (ec53842_1252_1_19017 ι ec_h0 C c k d s ec53842_1252_1_8377 Bool.true (nat_lit 15) (ec53842_1252_1_19016 ι ec_h0 C c k d s (ec53842_1252_1_11852 s) (ec53842_1252_1_18977 ι ec_h0 C c d) ec53842_1252_1_5298 ec53842_1252_1_6014 (ec53842_1252_1_19015 ι ec_h0 C c k d s ec53842_1252_1_1233 (ec53842_1252_1_11852 s) (ec53842_1252_1_12880 k d) (ec53842_1252_1_16673 ι ec_h0 C c k d s)) (ec53842_1252_1_19018 ι ec_h0 C c k d s ec53842_1252_1_2612 (ec53842_1252_1_18977 ι ec_h0 C c d) (ec53842_1252_1_14726 ι ec_h0 k d s) (ec53842_1252_1_16592 ι ec_h0 C c k d s)) (ec53842_1252_1_18958 ι ec_h0 C c k d s hs h))))) (ec53842_1252_1_17622 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_19014 ι ec_h0 C c k d s ec53842_1252_1_10108 ec53842_1252_1_10783 Bool.false Bool.true (ec53842_1252_1_19017 ι ec_h0 C c k d s ec53842_1252_1_10075 Bool.false (nat_lit 720895) (ec53842_1252_1_15698 ι ec_h0 C c k d s (ec53842_1252_1_18795 k d) (ec53842_1252_1_18960 k d) ec53842_1252_1_8878 ec53842_1252_1_6786 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_15692 ι ec_h0 C c k d s) (ec53842_1252_1_11842 k) (ec53842_1252_1_12446 d) ec53842_1252_1_5380 ec53842_1252_1_6900 (ec53842_1252_1_19015 ι ec_h0 C c k d s ec53842_1252_1_1464 (ec53842_1252_1_11842 k) (ec53842_1252_1_13374 k d s) (ec53842_1252_1_16663 ι ec_h0 C c k d s)) (ec53842_1252_1_19015 ι ec_h0 C c k d s ec53842_1252_1_4251 (ec53842_1252_1_12446 d) (ec53842_1252_1_19013 ι ec_h0 C c k d s) (ec53842_1252_1_19012 ι ec_h0 C c k d s))) (ec53842_1252_1_19018 ι ec_h0 C c k d s ec53842_1252_1_4113 (ec53842_1252_1_18960 k d) (ec53842_1252_1_15595 ι ec_h0 C c k d s) (ec53842_1252_1_16211 ι ec_h0 C c k d s)) (ec53842_1252_1_18956 ι ec_h0 C c S k genericMarker d))) (ec53842_1252_1_19014 ι ec_h0 C c k d s ec53842_1252_1_9733 ec53842_1252_1_8743 Bool.false Bool.true (ec53842_1252_1_19017 ι ec_h0 C c k d s ec53842_1252_1_9666 Bool.false (nat_lit 159) (ec53842_1252_1_17028 ι ec_h0 C c k d s (ec53842_1252_1_19019 ι ec_h0 C c d h_1))) (ec53842_1252_1_19017 ι ec_h0 C c k d s ec53842_1252_1_8654 Bool.true (nat_lit 720895) (ec53842_1252_1_19016 ι ec_h0 C c k d s ec53842_1252_1_859 (ec53842_1252_1_12446 d) ec53842_1252_1_4736 ec53842_1252_1_6939 (ec53842_1252_1_19015 ι ec_h0 C c k d s ec53842_1252_1_55 ec53842_1252_1_859 ec53842_1252_1_1473 (ec53842_1252_1_16714 ι ec_h0 C c k d s)) (ec53842_1252_1_19018 ι ec_h0 C c k d s ec53842_1252_1_4251 (ec53842_1252_1_12446 d) (ec53842_1252_1_19013 ι ec_h0 C c k d s) (ec53842_1252_1_19012 ι ec_h0 C c k d s)) (ec53842_1252_1_577 ec53842_1252_1_576 (ec53842_1252_1_12212 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec53842_1252_1_1522 (ec53842_1252_1_12431 d) ec53842_1252_1_7942 ec53842_1252_1_576 (ec53842_1252_1_12212 d) ec53842_1252_1_1429 ec53842_1252_1_2427 (ec53842_1252_1_14717 d) (ec53842_1252_1_13710 d) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_12979 d Bool.true (ec53842_1252_1_14912 d) (ec53842_1252_1_12970 d Bool.true (ec53842_1252_1_15280 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12564 d) ec53842_1252_1_3982 (ec53842_1252_1_12212 d) ec53842_1252_1_3810 ec53842_1252_1_2412 (ec53842_1252_1_15278 d) (ec53842_1252_1_13753 d) (ec53842_1252_1_19024_s841 ι ec_h0 C c S k genericMarker d s hs h h_1))))))))))))))))))))) (@Eq.refl Bool Bool.true)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19025_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19025_s841_oai
