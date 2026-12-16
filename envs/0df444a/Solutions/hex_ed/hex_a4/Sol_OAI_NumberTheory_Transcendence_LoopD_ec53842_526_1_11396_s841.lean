-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11396_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:32:41.984377+00:00
-- url     : https://prove2.me/submissions/013f1bdc-ba85-4355-a33e-203b35a50113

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
import Definitions.hex_3c.hex_f0.Def_OAIQ841OZ015
import Definitions.hex_85.hex_5d.Def_OAIQ841OZ018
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
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_b1.hex_1f.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11322_s841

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
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm
theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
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
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec53842_526_1_42 :
    ∀ {f g : Nat → Real}, @Eq (Nat → Real) f g → ∀ (a : Nat), @Eq Real (f a) (g a) :=
  @congrFun' Nat Real

private theorem ec53842_526_1_80 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Real), @Eq Nat a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Nat Real

private theorem ec53842_526_1_117 :
    ∀ {f₁ f₂ : Real → Prop} {a₁ a₂ : Real}, @Eq (Real → Prop) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Prop (f₁ a₁) (f₂ a₂) :=
  @congr Real Prop

private theorem ec53842_526_1_172 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec53842_526_1_176 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_526_1_178 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq Real a₁ a₂ → @Eq (Real → Prop) (f a₁) (f a₂) :=
  @congrArg Real (Real → Prop)

private theorem ec53842_526_1_184 :
    ∀ {a₁ a₂ : Real} (f : Real → Nat → Real), @Eq Real a₁ a₂ → @Eq (Nat → Real) (f a₁) (f a₂) :=
  @congrArg Real (Nat → Real)

private theorem ec53842_526_1_202 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_176 (nat_lit 0)

private theorem ec53842_526_1_231 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_172 (nat_lit 0)

private theorem ec53842_526_1_262 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_526_1_64 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_526_1_64

private theorem ec53842_526_1_312 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_526_1_234

private theorem ec53842_526_1_316 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_202 (nat_lit 1)

private theorem ec53842_526_1_318 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_231 (nat_lit 1)

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_367 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_526_1_222 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_370 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_412 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s ec53842_526_1_222 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_475 :
    @Eq Real ec53842_526_1_335 ec53842_526_1_335 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec53842_526_1_335

private theorem ec53842_526_1_477 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_533 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335

private theorem ec53842_526_1_545 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_526_1_335 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_335 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_526_1_335

private theorem ec53842_526_1_631 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s ec53842_526_1_464 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_656 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_685 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_754 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_758 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 → @LE.le Real Real.instLE ec53842_526_1_513 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513

private theorem ec53842_526_1_765 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_520

private theorem ec53842_526_1_1037 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_526_1_1706 :
    ∀ (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) b → @Eq Real x y → @Eq Real a b :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec53842_526_1_1638

private theorem ec53842_526_1_1711 :
    @Eq Real ec53842_526_1_1638 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec53842_526_1_1638

private theorem ec53842_526_1_1715 :
    ∀ (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec53842_526_1_1638

private theorem ec53842_526_1_1719 :
    ∀ (y a b c : Real), @Eq Real ec53842_526_1_1638 a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec53842_526_1_1638

private theorem ec53842_526_1_1781 :
    ∀ (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false ec53842_526_1_1638

private theorem ec53842_526_1_1834 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_540) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_540 ec53842_526_1_335 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_526_1_220)

private theorem ec53842_526_1_2134 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_526_1_1638 ec53842_526_1_335

private theorem ec53842_526_1_3142 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_218 ec53842_526_1_2745 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3153 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_306 ec53842_526_1_2741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3156 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3162 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_214 ec53842_526_1_2717 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3190 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3141

private theorem ec53842_526_1_3196 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3141

private theorem ec53842_526_1_3209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3244 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3141

private theorem ec53842_526_1_3254 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3264 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3225 → @LE.le Real Real.instLE y ec53842_526_1_3225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_3225

private theorem ec53842_526_1_3267 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3225 → @LE.le Real Real.instLE x ec53842_526_1_3225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_3225

private theorem ec53842_526_1_3272 :
    @LE.le Real Real.instLE ec53842_526_1_3225 ec53842_526_1_3225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_3225

private theorem ec53842_526_1_3285 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_3225 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_3225) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_3225) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_3225 (nat_lit 1048576)

private theorem ec53842_526_1_3294 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_3225

private theorem ec53842_526_1_3319 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225 → @LT.lt Real Real.instLT ec53842_526_1_3225 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225

private theorem ec53842_526_1_3329 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 n x → @LT.lt Real Real.instLT ec53842_526_1_3225 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_3225

private theorem ec53842_526_1_4114 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900 ec53842_526_1_222 ec53842_526_1_3900 :=
  ec53842_526_1_412 ec53842_526_1_3900

private theorem ec53842_526_1_4119 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_3900

private theorem ec53842_526_1_4124 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_3900

private theorem ec53842_526_1_4595 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 ec53842_526_1_474 ec53842_526_1_4353 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

private theorem ec53842_526_1_4599 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

private theorem ec53842_526_1_4628 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_474 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

private theorem ec53842_526_1_4632 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_474 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353

private theorem ec53842_526_1_4634 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4609 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4609 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_4609

private theorem ec53842_526_1_4639 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4609 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_4609

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_969 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145

private theorem ec53842_526_1_5193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_898 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165

private theorem ec53842_526_1_5336 :
    @LE.le Real Real.instLE ec53842_526_1_2699 ec53842_526_1_3225 :=
  ec53842_526_1_3264 ec53842_526_1_539 ec53842_526_1_2699 ec53842_526_1_3272

private theorem ec53842_526_1_5631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 (nat_lit 1)) :=
  ec53842_526_1_3156 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191

private theorem ec53842_526_1_5727 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3900 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_3900 ec53842_526_1_130 ec53842_526_1_3225 ec53842_526_1_1009 ec53842_526_1_4114

private theorem ec53842_526_1_5903 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 ec53842_526_1_192 ec53842_526_1_3918 :=
  ec53842_526_1_4599 ec53842_526_1_192 ec53842_526_1_540 ec53842_526_1_3918 ec53842_526_1_4595

private theorem ec53842_526_1_6144 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 ec53842_526_1_54 ec53842_526_1_964 :=
  ec53842_526_1_4599 ec53842_526_1_54 ec53842_526_1_3225 ec53842_526_1_964 ec53842_526_1_5903

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_526_1_6342 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (Nat.add ec53842_526_1_1028 ec53842_526_1_1618) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) (ec53842_526_1_362 ec53842_526_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3150) (ec53842_526_1_3148 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3150 ec53842_526_1_1028 ec53842_526_1_1618 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3150 ec53842_526_1_693 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_3150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3150) (ec53842_526_1_3162 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3150 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_743 ec53842_526_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3150 ec53842_526_1_335 ec53842_526_1_417 (nat_lit 69) (ec53842_526_1_3148 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3150 ec53842_526_1_1638 ec53842_526_1_748 (nat_lit 100) (ec53842_526_1_3162 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1))

private theorem ec53842_526_1_6344 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 ec53842_526_1_6342

private theorem ec53842_526_1_6360 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec53842_526_1_1638) :=
  ec53842_526_1_318 ec53842_526_1_335 ec53842_526_1_1638 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (Nat.add ec53842_526_1_1861 ec53842_526_1_1039) ec53842_526_1_335 ec53842_526_1_1778 ec53842_526_1_466 (Nat.mul (nat_lit 2) ec53842_526_1_708) ec53842_526_1_5631 (ec53842_526_1_3190 ec53842_526_1_1638 ec53842_526_1_708 (nat_lit 2) (ec53842_526_1_3153 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3141 ec53842_526_1_1861 ec53842_526_1_1039 Bool.true Bool.true (ec53842_526_1_3196 ec53842_526_1_1648 Bool.true (nat_lit 1) (ec53842_526_1_3244 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_629 ec53842_526_1_1003 (ec53842_526_1_3190 ec53842_526_1_335 ec53842_526_1_437 (nat_lit 69) (ec53842_526_1_3153 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3141 ec53842_526_1_1638 ec53842_526_1_600 (nat_lit 100) (ec53842_526_1_3156 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)) (ec53842_526_1_3196 ec53842_526_1_674 Bool.true (nat_lit 37) (ec53842_526_1_3244 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3141) ec53842_526_1_5631 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec53842_526_1_6372 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225 (ec53842_526_1_367 ec53842_526_1_3900 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3225 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_4122) (ec53842_526_1_4124 ec53842_526_1_130 ec53842_526_1_3225 ec53842_526_1_1009 ec53842_526_1_4114) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_4122 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_4122 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_4122 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_4122) (ec53842_526_1_4119 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5727) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_4122 ec53842_526_1_512 ec53842_526_1_3225 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_4122 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4124 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5727)) (ec53842_526_1_4119 ec53842_526_1_130 ec53842_526_1_3225 ec53842_526_1_1009 ec53842_526_1_4114) (ec53842_526_1_3285 ec53842_526_1_335 (ec53842_526_1_3267 ec53842_526_1_539 ec53842_526_1_2699 ec53842_526_1_3272)).1)))

private theorem ec53842_526_1_6424 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4661) (ec53842_526_1_5384 (ec53842_526_1_271 ec53842_526_1_3558 ec53842_526_1_3838))) (ec53842_526_1_233 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_1756 ec53842_526_1_2163)) ec53842_526_1_6006)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.1

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6437 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_228)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_228

private theorem ec53842_526_1_6441 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 25000) (instOfNatNat (nat_lit 25000))))) B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.overhead_def s B

private theorem ec53842_526_1_6465 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4661) (ec53842_526_1_5384 (ec53842_526_1_271 ec53842_526_1_3558 ec53842_526_1_3838))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6424 s genericMarker).1

private theorem ec53842_526_1_6488 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_5384 (ec53842_526_1_271 ec53842_526_1_3558 ec53842_526_1_3838)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6465 s genericMarker).2

private theorem ec53842_526_1_6507 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ @Fintype.card_pos b inst inst_1

private theorem ec53842_526_1_6517 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_545 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_526_1_6539 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_533 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_526_1_6541 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6456 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6456 s)

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6546 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6456 s)).2

private theorem ec53842_526_1_6547 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6456 s)).1

private theorem ec53842_526_1_6552 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6537 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6537 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6537 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) ↦ ec53842_526_1_316 (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6556 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6537 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6562 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LE.le Real Real.instLE (ec53842_526_1_6480 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6480 s)

private theorem ec53842_526_1_6603 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6469 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6469 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6469 s)

private theorem ec53842_526_1_6617 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6546 s).2.1

private theorem ec53842_526_1_6623 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6556 s).2

private theorem ec53842_526_1_6651 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6656 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6459 b inst)) (@Nat.cast Real Real.instNatCast s) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_526_1_6459 b inst) s hb

private theorem ec53842_526_1_6743 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6480 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6562 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6746 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) ↦ (ec53842_526_1_6435 s ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 12500))).1

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6786 :
    ∀ (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6699 b inst) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6699 b inst) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6699 b inst)

private theorem ec53842_526_1_6813 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_526_1_6772 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6823 :
    ∀ (s : Nat) (y z : Real), @Eq Real (ec53842_526_1_6772 s) y → @Eq Real y z → @Eq Real (ec53842_526_1_6772 s) z :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6836 :
    ∀ (s : Nat) (y : Real), @Eq Real (ec53842_526_1_6772 s) y → @Eq Real y (ec53842_526_1_6772 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6852 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6772 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_6867 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6563 s) B

private theorem ec53842_526_1_6883 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) y) b → @Eq Real x y → @Eq Real a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6902 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_228 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6905 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_253 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6925 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (ec53842_526_1_6802 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6802 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_526_1_6802 s B)

private theorem ec53842_526_1_6942 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ (ec53842_526_1_6902 s).1

private theorem ec53842_526_1_6944 :
    ∀ (s : Nat) (y : Real), @Eq Real (ec53842_526_1_6772 s) y → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6772 s)

private theorem ec53842_526_1_6951 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).1

private theorem ec53842_526_1_6958 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6902 s).2.1

private theorem ec53842_526_1_6968 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).2.1

private theorem ec53842_526_1_6972 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6913 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_526_1_6913 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6913 s)

private theorem ec53842_526_1_7014 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6940 s) (ec53842_526_1_6940 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6940 s)

private theorem ec53842_526_1_7036 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6562 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7140 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3358 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @id (ec53842_526_1_3358 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_3558 ec53842_526_1_3838 s (ec53842_526_1_6488 s genericMarker).2)

private theorem ec53842_526_1_7149 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LT.lt Real Real.instLT (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)))))))))))))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)

private theorem ec53842_526_1_7167 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6557 s p B)) (ec53842_526_1_140 (ec53842_526_1_6514 s)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_80 (ec53842_526_1_6557 s p B) (ec53842_526_1_6514 s) ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s)

private theorem ec53842_526_1_7177 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) (ec53842_526_1_6573 b inst))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6573 b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6602 s))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_526_1_6602 s) (ec53842_526_1_6573 b inst)).2.2.1

private theorem ec53842_526_1_7224 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

private theorem ec53842_526_1_7233 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_668 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

private theorem ec53842_526_1_7234 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6602 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6513 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7253 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_668 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

private theorem ec53842_526_1_7260 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) ec53842_526_1_668 (ec53842_526_1_7122 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)

private theorem ec53842_526_1_7267 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7272 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7275 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7280 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7302 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7237 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7237 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7237 s)

private theorem ec53842_526_1_7326 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3294 (nat_lit 2) (ec53842_526_1_140 s) (ec53842_526_1_7140 s genericMarker)

private theorem ec53842_526_1_7375 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).1 (ec53842_526_1_6556 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7476 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3319 (ec53842_526_1_140 s) ec53842_526_1_6372 (ec53842_526_1_3329 (nat_lit 3) (ec53842_526_1_140 s) (ec53842_526_1_7140 s genericMarker))

private theorem ec53842_526_1_7518 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_3225 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3329 (nat_lit 2) (ec53842_526_1_6523 s) (ec53842_526_1_7326 s genericMarker)

private theorem ec53842_526_1_7519 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3225 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3294 (nat_lit 1) (ec53842_526_1_6523 s) (ec53842_526_1_7326 s genericMarker)

private theorem ec53842_526_1_7552 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6721 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6721 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6721 s)).2.1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6469 s) ec53842_526_1_780).2.2.2.2.1 (ec53842_526_1_6547 s) ec53842_526_1_6344)

private theorem ec53842_526_1_7567 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) d t :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_755 (ec53842_526_1_7562 s B)

private theorem ec53842_526_1_7568 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_754 (ec53842_526_1_7562 s B)

private theorem ec53842_526_1_7576 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_685 (ec53842_526_1_7562 s B)

private theorem ec53842_526_1_7579 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_464 (ec53842_526_1_7562 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_631 (ec53842_526_1_7562 s B)

private theorem ec53842_526_1_7586 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7578 s B)

private theorem ec53842_526_1_7597 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7578 s B)

private theorem ec53842_526_1_7604 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6519 b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_558 (ec53842_526_1_6519 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_558 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_526_1_558 ec53842_526_1_335 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_526_1_303))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_526_1_303 (ec53842_526_1_6459 b inst) (ec53842_526_1_6507 b inst inst_1)).1

private theorem ec53842_526_1_7607 :
    ∀ (s : Nat) (B y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7578 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_526_1_7642 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6951 s (ec53842_526_1_7476 s genericMarker)

private theorem ec53842_526_1_7667 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7782 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) ec53842_526_1_480 ec53842_526_1_3522 :=
  fun (s : Nat) ↦ ec53842_526_1_7224 s ec53842_526_1_480 (ec53842_526_1_6814 s) ec53842_526_1_3522 (ec53842_526_1_7260 s)

private theorem ec53842_526_1_7786 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (a : Nat), @Eq Real (ec53842_526_1_6807 s p B a) (ec53842_526_1_6639 s a) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_42 (ec53842_526_1_6807 s p B) (ec53842_526_1_6639 s) (@ec53842_526_1_184 (ec53842_526_1_6710 s p B) (ec53842_526_1_6602 s) ec53842_526_1_1034 (ec53842_526_1_7167 s p B))

private theorem ec53842_526_1_7802 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_3319 (ec53842_526_1_6523 s) ec53842_526_1_6372 (ec53842_526_1_7518 s genericMarker)))

private theorem ec53842_526_1_7880 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6480 s))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7036 s (ec53842_526_1_6743 s (ec53842_526_1_6942 s (ec53842_526_1_7476 s genericMarker)))

private theorem ec53842_526_1_7996 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) ec53842_526_1_294 ec53842_526_1_1844 :=
  fun (s : Nat) ↦ ec53842_526_1_7224 s ec53842_526_1_294 ec53842_526_1_1638 ec53842_526_1_1844 (ec53842_526_1_7782 s)

private theorem ec53842_526_1_8070 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

private theorem ec53842_526_1_8071 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1697 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

private theorem ec53842_526_1_8075 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1697 (ec53842_526_1_8034 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

private theorem ec53842_526_1_8079 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1697 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)

private theorem ec53842_526_1_8080 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8081 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8083 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8084 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8085 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8087 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8090 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8064 s)

private theorem ec53842_526_1_8108 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) ec53842_526_1_335 ec53842_526_1_1730 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8064 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1730) :=
  fun (s : Nat) ↦ ec53842_526_1_8090 s ec53842_526_1_335 ec53842_526_1_1730

private theorem ec53842_526_1_8141 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6772 s) (ec53842_526_1_6721 s) :=
  fun (s : Nat) ↦ ec53842_526_1_6823 s (ec53842_526_1_6728 s) (ec53842_526_1_6721 s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_6728 s) (ec53842_526_1_6772 s) (ec53842_526_1_6836 s (ec53842_526_1_6728 s) (ec53842_526_1_7234 s))) (ec53842_526_1_6617 s)

private theorem ec53842_526_1_8182 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_186 (ec53842_526_1_7460 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7567 s B ec53842_526_1_186 (ec53842_526_1_6445 B) (ec53842_526_1_7460 s B) (ec53842_526_1_7579 s B)

private theorem ec53842_526_1_8198 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) ec53842_526_1_48 ec53842_526_1_930 :=
  fun (s : Nat) ↦ ec53842_526_1_7224 s ec53842_526_1_48 ec53842_526_1_513 ec53842_526_1_930 (ec53842_526_1_7996 s)

private theorem ec53842_526_1_8266 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1766 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

private theorem ec53842_526_1_8276 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

private theorem ec53842_526_1_8277 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

private theorem ec53842_526_1_8281 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) d t :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)

private theorem ec53842_526_1_8295 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8299 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8302 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8305 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8308 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8310 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8314 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8315 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8267 s b inst)

private theorem ec53842_526_1_8323 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) ec53842_526_1_335 ec53842_526_1_1894 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1894) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8302 s b inst ec53842_526_1_335 ec53842_526_1_1894

private theorem ec53842_526_1_8406 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_668 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7233 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419433040)) (ec53842_526_1_8198 s)

private theorem ec53842_526_1_8591 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_94 (ec53842_526_1_7099 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7567 s B ec53842_526_1_94 (ec53842_526_1_6760 s) (ec53842_526_1_7099 s B) (ec53842_526_1_8182 s B)

private theorem ec53842_526_1_8658 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6469 s) (ec53842_526_1_6480 s) (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6469 s)) (ec53842_526_1_6721 s) (ec53842_526_1_6752 s) (ec53842_526_1_1719 (ec53842_526_1_6469 s) ec53842_526_1_2556 (ec53842_526_1_6638 s) (ec53842_526_1_6752 s) ec53842_526_1_1711 (ec53842_526_1_6603 s) (ec53842_526_1_2134 (ec53842_526_1_6638 s) (ec53842_526_1_6638 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6638 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6469 s) ec53842_526_1_1638 (ec53842_526_1_6638 s) ec53842_526_1_2556 (ec53842_526_1_6752 s) (ec53842_526_1_6603 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6638 s) ec53842_526_1_335 (ec53842_526_1_6638 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6638 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6574 s)) (ec53842_526_1_6437 s)

private theorem ec53842_526_1_8773 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1547 (ec53842_526_1_7942 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_1547 (ec53842_526_1_6717 s) (ec53842_526_1_7942 s) (ec53842_526_1_8075 s)

private theorem ec53842_526_1_8808 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 d) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

private theorem ec53842_526_1_8810 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) d t :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

private theorem ec53842_526_1_8812 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3103 d) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

private theorem ec53842_526_1_8813 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)

private theorem ec53842_526_1_8814 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8815 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8817 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8818 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8819 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8822 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8823 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8824 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8825 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8826 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8809 s B b inst)

private theorem ec53842_526_1_8838 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) ec53842_526_1_335 ec53842_526_1_3193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_3193) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8826 s B b inst ec53842_526_1_335 ec53842_526_1_3193

private theorem ec53842_526_1_8927 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1683 (ec53842_526_1_8184 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1683 (ec53842_526_1_6717 s) (ec53842_526_1_8184 s b inst) (ec53842_526_1_8276 s b inst)

private theorem ec53842_526_1_8956 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6574 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_6944 s (ec53842_526_1_6574 s) (ec53842_526_1_6823 s (ec53842_526_1_6721 s) (ec53842_526_1_6574 s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_6721 s) (ec53842_526_1_6772 s) (ec53842_526_1_6836 s (ec53842_526_1_6721 s) (ec53842_526_1_8141 s))) (ec53842_526_1_8658 s))

private theorem ec53842_526_1_9020 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1469 (ec53842_526_1_7842 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_1469 (ec53842_526_1_6726 s) (ec53842_526_1_7842 s) (ec53842_526_1_8773 s)

private theorem ec53842_526_1_9074 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1697 ec53842_526_1_1312) :=
  fun (s : Nat) ↦ ec53842_526_1_8079 s ec53842_526_1_1312 (ec53842_526_1_6523 s) (ec53842_526_1_7714 s) (ec53842_526_1_9020 s)

private theorem ec53842_526_1_9075 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1312 (ec53842_526_1_7714 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_1312 (ec53842_526_1_6523 s) (ec53842_526_1_7714 s) (ec53842_526_1_9020 s)

private theorem ec53842_526_1_9079 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1542 (ec53842_526_1_8082 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1542 (ec53842_526_1_6726 s) (ec53842_526_1_8082 s b inst) (ec53842_526_1_8927 s b inst)

private theorem ec53842_526_1_9128 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_1087 (ec53842_526_1_7587 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_1087 (ec53842_526_1_6790 s) (ec53842_526_1_7587 s) (ec53842_526_1_9075 s)

private theorem ec53842_526_1_9140 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 ec53842_526_1_1441) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8277 s b inst ec53842_526_1_1441 (ec53842_526_1_6523 s) (ec53842_526_1_7984 s b inst) (ec53842_526_1_9079 s b inst)

private theorem ec53842_526_1_9141 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1441 (ec53842_526_1_7984 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1441 (ec53842_526_1_6523 s) (ec53842_526_1_7984 s b inst) (ec53842_526_1_9079 s b inst)

private theorem ec53842_526_1_9152 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_3015 (ec53842_526_1_8761 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_3015 (ec53842_526_1_6728 s) (ec53842_526_1_8761 s B b inst) (ec53842_526_1_8813 s B b inst)

private theorem ec53842_526_1_9154 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_850 (ec53842_526_1_7213 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_850 (ec53842_526_1_6952 s) (ec53842_526_1_7213 s) (ec53842_526_1_9128 s)

private theorem ec53842_526_1_9178 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_680 (ec53842_526_1_6986 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_680 ec53842_526_1_3225 (ec53842_526_1_6986 s) (ec53842_526_1_9154 s)

private theorem ec53842_526_1_9185 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1331 (ec53842_526_1_7905 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1331 (ec53842_526_1_6790 s) (ec53842_526_1_7905 s b inst) (ec53842_526_1_9141 s b inst)

private theorem ec53842_526_1_9195 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_386 ec53842_526_1_4095 :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_386 (ec53842_526_1_6634 s) ec53842_526_1_4095 (ec53842_526_1_9178 s)

private theorem ec53842_526_1_9222 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_207 ec53842_526_1_2708 :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_207 ec53842_526_1_1804 ec53842_526_1_2708 (ec53842_526_1_9195 s)

private theorem ec53842_526_1_9228 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_1127 (ec53842_526_1_7715 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_1127 (ec53842_526_1_6952 s) (ec53842_526_1_7715 s b inst) (ec53842_526_1_9185 s b inst)

private theorem ec53842_526_1_9245 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) ec53842_526_1_167 ec53842_526_1_987 :=
  fun (s : Nat) ↦ ec53842_526_1_8070 s ec53842_526_1_167 ec53842_526_1_1638 ec53842_526_1_987 (ec53842_526_1_9222 s)

private theorem ec53842_526_1_9265 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1697 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8079 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295180044290304077334745635880980)) (ec53842_526_1_9245 s)

private theorem ec53842_526_1_9271 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_952 (ec53842_526_1_7610 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_952 (ec53842_526_1_6706 b inst) (ec53842_526_1_7610 s b inst) (ec53842_526_1_9228 s b inst)

private theorem ec53842_526_1_9272 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2869 (ec53842_526_1_8740 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2869 (ec53842_526_1_6952 s) (ec53842_526_1_8740 s B b inst) (ec53842_526_1_9152 s B b inst)

private theorem ec53842_526_1_9300 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_672 (ec53842_526_1_6974 s) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_672 (ec53842_526_1_7188 s b inst) (ec53842_526_1_6974 s) (ec53842_526_1_9271 s b inst)

private theorem ec53842_526_1_9326 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_409 ec53842_526_1_4079 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_409 (ec53842_526_1_6634 s) ec53842_526_1_4079 (ec53842_526_1_9300 s b inst)

private theorem ec53842_526_1_9341 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_3319 (ec53842_526_1_6726 s) ec53842_526_1_6372 (ec53842_526_1_3329 (nat_lit 1) (ec53842_526_1_6726 s) (ec53842_526_1_7519 s genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 419433040) ec53842_526_1_668 (ec53842_526_1_7122 s) (Nat.add ec53842_526_1_3586 ec53842_526_1_3466) ec53842_526_1_2433 (ec53842_526_1_6814 s) (Nat.add ec53842_526_1_1099 ec53842_526_1_1442) (ec53842_526_1_768 ec53842_526_1_480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7237 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1099 ec53842_526_1_1442 (ec53842_526_1_7233 s ec53842_526_1_48 ec53842_526_1_513 ec53842_526_1_930 (ec53842_526_1_7996 s)) (ec53842_526_1_7275 s ec53842_526_1_1638 ec53842_526_1_1251 (nat_lit 64) (ec53842_526_1_7233 s ec53842_526_1_294 ec53842_526_1_1638 ec53842_526_1_1844 (ec53842_526_1_7782 s)))) (ec53842_526_1_7253 s ec53842_526_1_480 (ec53842_526_1_6814 s) ec53842_526_1_3522 (ec53842_526_1_7260 s)) (nat_lit 9) (@Eq.refl Bool Bool.true) (ec53842_526_1_7280 s ec53842_526_1_3586 ec53842_526_1_3466 Bool.true Bool.true (ec53842_526_1_7280 s ec53842_526_1_1519 ec53842_526_1_2566 Bool.false Bool.true (ec53842_526_1_7267 s ec53842_526_1_1326 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7237 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1092 (nat_lit 0) (ec53842_526_1_7253 s ec53842_526_1_48 ec53842_526_1_513 ec53842_526_1_930 (ec53842_526_1_7996 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7237 s)) ec53842_526_1_1048)) (ec53842_526_1_7267 s ec53842_526_1_2418 Bool.true (nat_lit 63) (ec53842_526_1_7302 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1433 ec53842_526_1_1069 (ec53842_526_1_7272 s ec53842_526_1_1638 ec53842_526_1_1305 (nat_lit 10) (ec53842_526_1_7253 s ec53842_526_1_294 ec53842_526_1_1638 ec53842_526_1_1844 (ec53842_526_1_7782 s))) (ec53842_526_1_7275 s ec53842_526_1_335 ec53842_526_1_846 (nat_lit 7) (ec53842_526_1_8406 s)) ec53842_526_1_6331))) (ec53842_526_1_7280 s ec53842_526_1_2558 ec53842_526_1_1370 Bool.true Bool.true (ec53842_526_1_7267 s ec53842_526_1_2378 Bool.true (nat_lit 9) (ec53842_526_1_7302 s ec53842_526_1_528 (ec53842_526_1_6814 s) ec53842_526_1_1054 ec53842_526_1_1478 (ec53842_526_1_7272 s ec53842_526_1_335 ec53842_526_1_973 (nat_lit 10485760) (ec53842_526_1_7253 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419433040)) (ec53842_526_1_8198 s))) (ec53842_526_1_7233 s ec53842_526_1_480 (ec53842_526_1_6814 s) ec53842_526_1_3522 (ec53842_526_1_7260 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_526_1_528 ec53842_526_1_3225 (ec53842_526_1_6814 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 46137348) ec53842_526_1_474 ec53842_526_1_4353 (Nat.add ec53842_526_1_2132 ec53842_526_1_2047) ec53842_526_1_528 ec53842_526_1_3225 (Nat.mul (nat_lit 10485760) ec53842_526_1_576) (ec53842_526_1_511 ec53842_526_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_4609 ec53842_526_1_335 ec53842_526_1_576 (nat_lit 10485760) (ec53842_526_1_4632 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46137348)) ec53842_526_1_6144)) (ec53842_526_1_4628 ec53842_526_1_54 ec53842_526_1_3225 ec53842_526_1_964 ec53842_526_1_5903) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_4609 ec53842_526_1_2132 ec53842_526_1_2047 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_4609 ec53842_526_1_1975 Bool.false (nat_lit 1048575) (ec53842_526_1_4634 ec53842_526_1_524 ec53842_526_1_540 ec53842_526_1_889 ec53842_526_1_1117 (ec53842_526_1_4639 ec53842_526_1_335 ec53842_526_1_665 (nat_lit 10) (ec53842_526_1_4628 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46137348)) ec53842_526_1_6144)) (ec53842_526_1_4632 ec53842_526_1_192 ec53842_526_1_540 ec53842_526_1_3918 ec53842_526_1_4595) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_540 ec53842_526_1_524 ec53842_526_1_1834))) (ec53842_526_1_4634 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_540) ec53842_526_1_3225 ec53842_526_1_1282 ec53842_526_1_1010 (ec53842_526_1_4639 ec53842_526_1_540 ec53842_526_1_1223 (nat_lit 1048576) (ec53842_526_1_4628 ec53842_526_1_192 ec53842_526_1_540 ec53842_526_1_3918 ec53842_526_1_4595)) (ec53842_526_1_4632 ec53842_526_1_54 ec53842_526_1_3225 ec53842_526_1_964 ec53842_526_1_5903) (ec53842_526_1_3285 ec53842_526_1_540 (ec53842_526_1_3267 ec53842_526_1_767 ec53842_526_1_1989 ec53842_526_1_5336)).1))) (ec53842_526_1_3329 (nat_lit 0) (ec53842_526_1_6814 s) (ec53842_526_1_3294 (nat_lit 0) (ec53842_526_1_6726 s) (ec53842_526_1_7519 s genericMarker)))))) (ec53842_526_1_7267 s ec53842_526_1_1161 Bool.true (nat_lit 104857151) (ec53842_526_1_7302 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_846 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7237 s)) (ec53842_526_1_8406 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))

private theorem ec53842_526_1_9343 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_196 ec53842_526_1_2756 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_196 ec53842_526_1_1804 ec53842_526_1_2756 (ec53842_526_1_9326 s b inst)

private theorem ec53842_526_1_9362 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (ec53842_526_1_6772 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 ec53842_526_1_2786) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8808 s B b inst ec53842_526_1_2786 (ec53842_526_1_6772 s) (ec53842_526_1_8705 s B b inst) (ec53842_526_1_9272 s B b inst)

private theorem ec53842_526_1_9363 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2786 (ec53842_526_1_8705 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2786 (ec53842_526_1_6772 s) (ec53842_526_1_8705 s B b inst) (ec53842_526_1_9272 s B b inst)

private theorem ec53842_526_1_9364 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_68 ec53842_526_1_831 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8281 s b inst ec53842_526_1_68 ec53842_526_1_1638 ec53842_526_1_831 (ec53842_526_1_9343 s b inst)

private theorem ec53842_526_1_9365 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 ec53842_526_1_68) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8277 s b inst ec53842_526_1_68 ec53842_526_1_1638 ec53842_526_1_831 (ec53842_526_1_9343 s b inst)

private theorem ec53842_526_1_9387 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 (nat_lit 1)) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8277 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475337283820580319851995025794662800)) (ec53842_526_1_9364 s b inst)

private theorem ec53842_526_1_9403 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_1894) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8323 s b inst (nat_lit 1048576) (ec53842_526_1_9387 s b inst)

private theorem ec53842_526_1_9430 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2625 (ec53842_526_1_8682 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2625 (ec53842_526_1_6537 s) (ec53842_526_1_8682 s B b inst) (ec53842_526_1_9363 s B b inst)

private theorem ec53842_526_1_9431 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (ec53842_526_1_6537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 ec53842_526_1_2625) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8808 s B b inst ec53842_526_1_2625 (ec53842_526_1_6537 s) (ec53842_526_1_8682 s B b inst) (ec53842_526_1_9363 s B b inst)

private theorem ec53842_526_1_9480 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2507 (ec53842_526_1_8655 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2507 (ec53842_526_1_7209 s b inst) (ec53842_526_1_8655 s B b inst) (ec53842_526_1_9430 s B b inst)

private theorem ec53842_526_1_9512 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2336 (ec53842_526_1_8616 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2336 (ec53842_526_1_7165 s b inst) (ec53842_526_1_8616 s B b inst) (ec53842_526_1_9480 s B b inst)

private theorem ec53842_526_1_9531 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2203 (ec53842_526_1_8587 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2203 (ec53842_526_1_6445 B) (ec53842_526_1_8587 s B b inst) (ec53842_526_1_9512 s B b inst)

private theorem ec53842_526_1_9546 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2042 (ec53842_526_1_8551 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_2042 (ec53842_526_1_6760 s) (ec53842_526_1_8551 s B b inst) (ec53842_526_1_9531 s B b inst)

private theorem ec53842_526_1_9558 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1940 (ec53842_526_1_8416 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1940 (ec53842_526_1_6946 s B) (ec53842_526_1_8416 s b inst) (ec53842_526_1_9546 s B b inst)

private theorem ec53842_526_1_9575 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1734 (ec53842_526_1_8293 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1734 (ec53842_526_1_6726 s) (ec53842_526_1_8293 s b inst) (ec53842_526_1_9558 s B b inst)

private theorem ec53842_526_1_9588 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1664 (ec53842_526_1_8225 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1664 (ec53842_526_1_6523 s) (ec53842_526_1_8225 s b inst) (ec53842_526_1_9575 s B b inst)

private theorem ec53842_526_1_9599 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1552 (ec53842_526_1_8144 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1552 (ec53842_526_1_6790 s) (ec53842_526_1_8144 s b inst) (ec53842_526_1_9588 s B b inst)

private theorem ec53842_526_1_9612 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1399 (ec53842_526_1_7978 s b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1399 (ec53842_526_1_6940 s) (ec53842_526_1_7978 s b inst) (ec53842_526_1_9599 s B b inst)

private theorem ec53842_526_1_9623 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1292 (ec53842_526_1_7819 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1292 (ec53842_526_1_7124 s b inst) (ec53842_526_1_7819 s) (ec53842_526_1_9612 s B b inst)

private theorem ec53842_526_1_9635 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_1154 (ec53842_526_1_7681 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_1154 (ec53842_526_1_6634 s) (ec53842_526_1_7681 s) (ec53842_526_1_9623 s B b inst)

private theorem ec53842_526_1_9644 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_957 (ec53842_526_1_7630 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_957 ec53842_526_1_1804 (ec53842_526_1_7630 s) (ec53842_526_1_9635 s B b inst)

private theorem ec53842_526_1_9654 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_695 (ec53842_526_1_7570 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_695 ec53842_526_1_1638 (ec53842_526_1_7570 s) (ec53842_526_1_9644 s B b inst)

private theorem ec53842_526_1_9663 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_494 (ec53842_526_1_7211 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_494 (ec53842_526_1_6862 s) (ec53842_526_1_7211 s) (ec53842_526_1_9654 s B b inst)

private theorem ec53842_526_1_9672 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_288 (ec53842_526_1_7012 s) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_288 ec53842_526_1_513 (ec53842_526_1_7012 s) (ec53842_526_1_9663 s B b inst)

private theorem ec53842_526_1_9673 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3103 ec53842_526_1_288) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8812 s B b inst ec53842_526_1_288 ec53842_526_1_513 (ec53842_526_1_7012 s) (ec53842_526_1_9663 s B b inst)

private theorem ec53842_526_1_9680 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_90 ec53842_526_1_901 :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8810 s B b inst ec53842_526_1_90 (ec53842_526_1_6721 s) ec53842_526_1_901 (ec53842_526_1_9672 s B b inst)

private theorem ec53842_526_1_9688 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8808 s B b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 950737950171172051174067798566509800)) (ec53842_526_1_9680 s B b inst)

private theorem ec53842_526_1_9696 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3193) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8838 s B b inst (nat_lit 1048576) (ec53842_526_1_9688 s B b inst)

private theorem ec53842_526_1_9770 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5491 ec53842_526_1_5474) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5491 ec53842_526_1_5474 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5473 Bool.false (nat_lit 49) (ec53842_526_1_8822 s B b inst (ec53842_526_1_7165 s b inst) (ec53842_526_1_7209 s b inst) ec53842_526_1_4339 ec53842_526_1_4360 (ec53842_526_1_8812 s B b inst ec53842_526_1_2336 (ec53842_526_1_7165 s b inst) (ec53842_526_1_8616 s B b inst) (ec53842_526_1_9480 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_2507 (ec53842_526_1_7209 s b inst) (ec53842_526_1_8655 s B b inst) (ec53842_526_1_9430 s B b inst)) (ec53842_526_1_7177 s b inst))) (ec53842_526_1_8824 s B b inst ec53842_526_1_5437 Bool.false (nat_lit 49) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_4453 ec53842_526_1_4212 (ec53842_526_1_8812 s B b inst ec53842_526_1_2625 (ec53842_526_1_6537 s) (ec53842_526_1_8682 s B b inst) (ec53842_526_1_9363 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_2042 (ec53842_526_1_6760 s) (ec53842_526_1_8551 s B b inst) (ec53842_526_1_9531 s B b inst)) (ec53842_526_1_6623 s)))

private theorem ec53842_526_1_9773 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3347 ec53842_526_1_4066) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_3347 ec53842_526_1_4066 (ec53842_526_1_8823 s B b inst ec53842_526_1_335 ec53842_526_1_3222 (nat_lit 18446744073709551616) (ec53842_526_1_8812 s B b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 950737950171172051174067798566509800)) (ec53842_526_1_9680 s B b inst))) (ec53842_526_1_8808 s B b inst ec53842_526_1_1734 (ec53842_526_1_6726 s) (ec53842_526_1_8293 s b inst) (ec53842_526_1_9558 s B b inst))

private theorem ec53842_526_1_9776 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 (ec53842_526_1_6634 s))) (Nat.add ec53842_526_1_3643 ec53842_526_1_3723) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8815 s B b inst ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_3643 ec53842_526_1_3723 (ec53842_526_1_8812 s B b inst ec53842_526_1_957 ec53842_526_1_1804 (ec53842_526_1_7630 s) (ec53842_526_1_9635 s B b inst)) (ec53842_526_1_8812 s B b inst ec53842_526_1_1154 (ec53842_526_1_6634 s) (ec53842_526_1_7681 s) (ec53842_526_1_9623 s B b inst))

private theorem ec53842_526_1_9813 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (ec53842_526_1_6790 s) ec53842_526_1_3958 → @Eq Real (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5075 ec53842_526_1_3958) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8819 s B b inst (ec53842_526_1_6756 s) (ec53842_526_1_6790 s) ec53842_526_1_5075 ec53842_526_1_3958 (ec53842_526_1_9776 s B b inst)

private theorem ec53842_526_1_9815 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4053 ec53842_526_1_3299) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8825 s B b inst (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_4053 ec53842_526_1_3299 (ec53842_526_1_8808 s B b inst ec53842_526_1_1664 (ec53842_526_1_6523 s) (ec53842_526_1_8225 s b inst) (ec53842_526_1_9575 s B b inst)) (ec53842_526_1_9696 s B b inst)

private theorem ec53842_526_1_9817 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add ec53842_526_1_5341 ec53842_526_1_5980) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8085 s ec53842_526_1_5341 ec53842_526_1_5980 Bool.false Bool.true (ec53842_526_1_8085 s ec53842_526_1_4237 ec53842_526_1_3996 Bool.false Bool.false (ec53842_526_1_8080 s ec53842_526_1_4173 Bool.false (nat_lit 5242879) (ec53842_526_1_8087 s (ec53842_526_1_6952 s) (ec53842_526_1_6790 s) ec53842_526_1_2461 ec53842_526_1_2609 (ec53842_526_1_8071 s ec53842_526_1_850 (ec53842_526_1_6952 s) (ec53842_526_1_7213 s) (ec53842_526_1_9128 s)) (ec53842_526_1_8079 s ec53842_526_1_1087 (ec53842_526_1_6790 s) (ec53842_526_1_7587 s) (ec53842_526_1_9075 s)) (ec53842_526_1_8956 s))) (ec53842_526_1_8080 s ec53842_526_1_3909 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8064 s) ec53842_526_1_1905 ec53842_526_1_3225 ec53842_526_1_2219 ec53842_526_1_2323 (ec53842_526_1_8081 s ec53842_526_1_1804 ec53842_526_1_2018 (nat_lit 1048576) (ec53842_526_1_8071 s ec53842_526_1_207 ec53842_526_1_1804 ec53842_526_1_2708 (ec53842_526_1_9195 s))) (ec53842_526_1_8079 s ec53842_526_1_680 ec53842_526_1_3225 (ec53842_526_1_6986 s) (ec53842_526_1_9154 s)) (ec53842_526_1_3285 ec53842_526_1_1804 (ec53842_526_1_3264 ec53842_526_1_767 ec53842_526_1_1989 ec53842_526_1_5336)).1))) (ec53842_526_1_8085 s ec53842_526_1_4981 ec53842_526_1_5571 Bool.true Bool.true (ec53842_526_1_8080 s ec53842_526_1_4917 Bool.true (nat_lit 78643199994) (ec53842_526_1_8084 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2940 ec53842_526_1_3981 (ec53842_526_1_8081 s (ec53842_526_1_6726 s) ec53842_526_1_2879 (nat_lit 65536) (ec53842_526_1_8071 s ec53842_526_1_1469 (ec53842_526_1_6726 s) (ec53842_526_1_7842 s) (ec53842_526_1_8773 s))) (ec53842_526_1_8083 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2752 ec53842_526_1_1897 (ec53842_526_1_9074 s) (ec53842_526_1_8108 s (nat_lit 1048576) (ec53842_526_1_9265 s))) (ec53842_526_1_7802 s genericMarker))) (ec53842_526_1_8085 s ec53842_526_1_4805 ec53842_526_1_4117 Bool.false Bool.true (ec53842_526_1_8080 s ec53842_526_1_4778 Bool.false (nat_lit 5242879) (ec53842_526_1_8087 s (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) ec53842_526_1_2617 ec53842_526_1_3768 (ec53842_526_1_8071 s ec53842_526_1_1087 (ec53842_526_1_6790 s) (ec53842_526_1_7587 s) (ec53842_526_1_9075 s)) (ec53842_526_1_8083 s ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2057 ec53842_526_1_2181 (ec53842_526_1_8079 s ec53842_526_1_207 ec53842_526_1_1804 ec53842_526_1_2708 (ec53842_526_1_9195 s)) (ec53842_526_1_8079 s ec53842_526_1_386 (ec53842_526_1_6634 s) ec53842_526_1_4095 (ec53842_526_1_9178 s))) (ec53842_526_1_7880 s genericMarker))) (ec53842_526_1_8080 s ec53842_526_1_4026 Bool.true (nat_lit 5153960754872319) (ec53842_526_1_8084 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1927 ec53842_526_1_2855 (ec53842_526_1_8081 s ec53842_526_1_335 ec53842_526_1_1795 (nat_lit 18446744073709551616) (ec53842_526_1_8071 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295180044290304077334745635880980)) (ec53842_526_1_9245 s))) (ec53842_526_1_8079 s ec53842_526_1_1469 (ec53842_526_1_6726 s) (ec53842_526_1_7842 s) (ec53842_526_1_8773 s)) (ec53842_526_1_9341 s genericMarker)))))

private theorem ec53842_526_1_9860 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 ec53842_526_1_1796) (Nat.add ec53842_526_1_3654 ec53842_526_1_3608) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8825 s B b inst ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_3654 ec53842_526_1_3608 (ec53842_526_1_8808 s B b inst ec53842_526_1_957 ec53842_526_1_1804 (ec53842_526_1_7630 s) (ec53842_526_1_9635 s B b inst)) (ec53842_526_1_8826 s B b inst ec53842_526_1_1638 ec53842_526_1_3537 (nat_lit 1) (ec53842_526_1_8808 s B b inst ec53842_526_1_695 ec53842_526_1_1638 (ec53842_526_1_7570 s) (ec53842_526_1_9644 s B b inst)))

private theorem ec53842_526_1_9874 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add ec53842_526_1_4726 ec53842_526_1_5831) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8308 s b inst ec53842_526_1_4726 ec53842_526_1_5831 Bool.true Bool.true (ec53842_526_1_8299 s b inst ec53842_526_1_4652 Bool.true (nat_lit 99) (ec53842_526_1_8315 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) ec53842_526_1_1804) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1638 ec53842_526_1_512) ec53842_526_1_2394 ec53842_526_1_3624 (ec53842_526_1_8310 s b inst ec53842_526_1_1804 ec53842_526_1_2243 (nat_lit 65536) (ec53842_526_1_8266 s b inst ec53842_526_1_196 ec53842_526_1_1804 ec53842_526_1_2756 (ec53842_526_1_9326 s b inst))) (ec53842_526_1_8305 s b inst ec53842_526_1_1638 ec53842_526_1_512 ec53842_526_1_2112 ec53842_526_1_2119 (ec53842_526_1_9365 s b inst) (ec53842_526_1_9403 s b inst)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false ec53842_526_1_1638).2.1 ec53842_526_1_6344))) (ec53842_526_1_8308 s b inst ec53842_526_1_5124 ec53842_526_1_4908 Bool.true Bool.false (ec53842_526_1_8299 s b inst ec53842_526_1_5100 Bool.true (nat_lit 98297446399) (ec53842_526_1_8315 s b inst (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3173 ec53842_526_1_4153 (ec53842_526_1_8310 s b inst (ec53842_526_1_6726 s) ec53842_526_1_3086 (nat_lit 65536) (ec53842_526_1_8266 s b inst ec53842_526_1_1542 (ec53842_526_1_6726 s) (ec53842_526_1_8082 s b inst) (ec53842_526_1_8927 s b inst))) (ec53842_526_1_8305 s b inst (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3029 ec53842_526_1_2119 (ec53842_526_1_9140 s b inst) (ec53842_526_1_9403 s b inst)) (ec53842_526_1_7802 s genericMarker))) (ec53842_526_1_8299 s b inst ec53842_526_1_4861 Bool.false (nat_lit 6553599) (ec53842_526_1_8295 s b inst (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) ec53842_526_1_2871 ec53842_526_1_3933 (ec53842_526_1_8266 s b inst ec53842_526_1_1331 (ec53842_526_1_6790 s) (ec53842_526_1_7905 s b inst) (ec53842_526_1_9141 s b inst)) (ec53842_526_1_8305 s b inst ec53842_526_1_1804 (ec53842_526_1_6634 s) ec53842_526_1_2247 ec53842_526_1_2320 (ec53842_526_1_8277 s b inst ec53842_526_1_196 ec53842_526_1_1804 ec53842_526_1_2756 (ec53842_526_1_9326 s b inst)) (ec53842_526_1_8277 s b inst ec53842_526_1_409 (ec53842_526_1_6634 s) ec53842_526_1_4079 (ec53842_526_1_9300 s b inst))) (ec53842_526_1_7880 s genericMarker))))

private theorem ec53842_526_1_9890 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) ec53842_526_1_6033 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add ec53842_526_1_6057 ec53842_526_1_6033) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8308 s b inst ec53842_526_1_6057 ec53842_526_1_6033 Bool.true Bool.true (ec53842_526_1_9874 s genericMarker b inst)

private theorem ec53842_526_1_9934 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3347 ec53842_526_1_4066) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9773 s B b inst (ec53842_526_1_9341 s genericMarker)

private theorem ec53842_526_1_9951 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_7209 s b inst) (ec53842_526_1_7510 s b inst) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4358 ec53842_526_1_5172) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8822 s B b inst (ec53842_526_1_7209 s b inst) (ec53842_526_1_7510 s b inst) ec53842_526_1_4358 ec53842_526_1_5172 (ec53842_526_1_8812 s B b inst ec53842_526_1_2507 (ec53842_526_1_7209 s b inst) (ec53842_526_1_8655 s B b inst) (ec53842_526_1_9430 s B b inst)) (ec53842_526_1_8825 s B b inst (ec53842_526_1_7124 s b inst) (ec53842_526_1_6940 s) ec53842_526_1_3810 ec53842_526_1_3929 (ec53842_526_1_8808 s B b inst ec53842_526_1_1292 (ec53842_526_1_7124 s b inst) (ec53842_526_1_7819 s) (ec53842_526_1_9612 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_1399 (ec53842_526_1_6940 s) (ec53842_526_1_7978 s b inst) (ec53842_526_1_9599 s B b inst)))

private theorem ec53842_526_1_9961 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 12884901887999999)) ec53842_526_1_5085) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5085 Bool.true (nat_lit 12884901887999999) (ec53842_526_1_9934 s genericMarker B b inst)

private theorem ec53842_526_1_9996 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_5575 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5130 ec53842_526_1_5575) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5130 ec53842_526_1_5575 Bool.true Bool.true (ec53842_526_1_9961 s genericMarker B b inst)

private theorem ec53842_526_1_10001 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4358 ec53842_526_1_5172) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9951 s B b inst (ec53842_526_1_6883 s (ec53842_526_1_6699 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6519 b inst) ec53842_526_1_540) (ec53842_526_1_7209 s b inst) (ec53842_526_1_7510 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6888 s (ec53842_526_1_6699 b inst)) (ec53842_526_1_7209 s b inst) (ec53842_526_1_7306 s b inst) (ec53842_526_1_6813 s (ec53842_526_1_6699 b inst) (ec53842_526_1_6913 s) (ec53842_526_1_6871 b inst) (ec53842_526_1_7306 s b inst) (ec53842_526_1_6852 s) (ec53842_526_1_6786 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6699 b inst) (ec53842_526_1_6913 s) ec53842_526_1_335 (ec53842_526_1_6913 s) (ec53842_526_1_6972 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6699 b inst) (ec53842_526_1_6772 s) (ec53842_526_1_6871 b inst) (ec53842_526_1_6913 s) (ec53842_526_1_7306 s b inst) (ec53842_526_1_6786 b inst) (ec53842_526_1_6852 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6699 b inst) ec53842_526_1_335 (ec53842_526_1_6913 s) (ec53842_526_1_6913 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6913 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst) ec53842_526_1_540 (ec53842_526_1_7124 s b inst) (ec53842_526_1_6940 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_7124 s b inst)) (ec53842_526_1_7014 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_526_1_6459 b inst) ec53842_526_1_220))

private theorem ec53842_526_1_10030 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add ec53842_526_1_5608 ec53842_526_1_5925) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8308 s b inst ec53842_526_1_5608 ec53842_526_1_5925 Bool.true Bool.false (ec53842_526_1_8308 s b inst ec53842_526_1_4484 ec53842_526_1_4746 Bool.false Bool.true (ec53842_526_1_8299 s b inst ec53842_526_1_4386 Bool.false (nat_lit 6553599) (ec53842_526_1_8314 s b inst (ec53842_526_1_6706 b inst) (ec53842_526_1_6523 s) ec53842_526_1_2623 ec53842_526_1_3029 (ec53842_526_1_8266 s b inst ec53842_526_1_952 (ec53842_526_1_6706 b inst) (ec53842_526_1_7610 s b inst) (ec53842_526_1_9228 s b inst)) (ec53842_526_1_9140 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec53842_526_1_6519 b inst) (ec53842_526_1_140 s) (ec53842_526_1_6656 s b inst hb) (ec53842_526_1_7604 b inst inst_1)))) (ec53842_526_1_8308 s b inst ec53842_526_1_2279 ec53842_526_1_3880 Bool.true Bool.true (ec53842_526_1_8299 s b inst ec53842_526_1_2066 Bool.true (nat_lit 118834320955145079853484227843194809) (ec53842_526_1_8315 s b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1894 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8267 s b inst)) (ec53842_526_1_9387 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8299 s b inst ec53842_526_1_3757 Bool.true (nat_lit 65536) (ec53842_526_1_8315 s b inst ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2157 ec53842_526_1_2035 (ec53842_526_1_8310 s b inst ec53842_526_1_1638 ec53842_526_1_2107 (nat_lit 100) (ec53842_526_1_8266 s b inst ec53842_526_1_68 ec53842_526_1_1638 ec53842_526_1_831 (ec53842_526_1_9343 s b inst))) (ec53842_526_1_8323 s b inst (nat_lit 70) (ec53842_526_1_9387 s b inst)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)))) (ec53842_526_1_8308 s b inst ec53842_526_1_4752 ec53842_526_1_5508 Bool.false Bool.false (ec53842_526_1_8299 s b inst ec53842_526_1_4686 Bool.false (nat_lit 6553599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8267 s b inst) (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_3077 ec53842_526_1_3246 (ec53842_526_1_8310 s b inst (ec53842_526_1_6523 s) ec53842_526_1_3012 (nat_lit 25000) (ec53842_526_1_8266 s b inst ec53842_526_1_1441 (ec53842_526_1_6523 s) (ec53842_526_1_7984 s b inst) (ec53842_526_1_9079 s b inst))) (ec53842_526_1_8277 s b inst ec53842_526_1_1683 (ec53842_526_1_6717 s) (ec53842_526_1_8184 s b inst) (ec53842_526_1_8276 s b inst)) (ec53842_526_1_6968 s))) (ec53842_526_1_8308 s b inst ec53842_526_1_4422 ec53842_526_1_4476 Bool.false Bool.false (ec53842_526_1_8299 s b inst ec53842_526_1_4333 Bool.false (nat_lit 6553599) (ec53842_526_1_8295 s b inst (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) ec53842_526_1_2305 ec53842_526_1_3133 (ec53842_526_1_8266 s b inst ec53842_526_1_409 (ec53842_526_1_6634 s) ec53842_526_1_4079 (ec53842_526_1_9300 s b inst)) (ec53842_526_1_8302 s b inst (ec53842_526_1_6523 s) ec53842_526_1_3029 (nat_lit 10000) (ec53842_526_1_9140 s b inst)) (ec53842_526_1_6958 s))) (ec53842_526_1_8299 s b inst ec53842_526_1_4372 Bool.false (nat_lit 6553599) (ec53842_526_1_8295 s b inst (ec53842_526_1_6952 s) (ec53842_526_1_6790 s) ec53842_526_1_2705 ec53842_526_1_2877 (ec53842_526_1_8266 s b inst ec53842_526_1_1127 (ec53842_526_1_6952 s) (ec53842_526_1_7715 s b inst) (ec53842_526_1_9185 s b inst)) (ec53842_526_1_8277 s b inst ec53842_526_1_1331 (ec53842_526_1_6790 s) (ec53842_526_1_7905 s b inst) (ec53842_526_1_9141 s b inst)) (ec53842_526_1_8956 s)))))

private theorem ec53842_526_1_10031 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 49)) ec53842_526_1_5742) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5742 Bool.false (nat_lit 49) (ec53842_526_1_10001 s B b inst)

private theorem ec53842_526_1_10032 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3601 ec53842_526_1_3342) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3601 ec53842_526_1_3342 (ec53842_526_1_8823 s B b inst ec53842_526_1_1638 ec53842_526_1_3544 (nat_lit 100) (ec53842_526_1_8812 s B b inst ec53842_526_1_695 ec53842_526_1_1638 (ec53842_526_1_7570 s) (ec53842_526_1_9644 s B b inst))) (ec53842_526_1_8838 s B b inst (nat_lit 70) (ec53842_526_1_9688 s B b inst))

private theorem ec53842_526_1_10033 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3601 ec53842_526_1_3342) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10032 s B b inst OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec53842_526_1_10038 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) ec53842_526_1_6262 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add ec53842_526_1_6168 ec53842_526_1_6262) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8308 s b inst ec53842_526_1_6168 ec53842_526_1_6262 Bool.true Bool.true (ec53842_526_1_10030 s b inst inst_1 hb)

private theorem ec53842_526_1_10084 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 196607)) ec53842_526_1_4878) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_4878 Bool.true (nat_lit 196607) (ec53842_526_1_10033 s B b inst)

private theorem ec53842_526_1_10101 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5431 ec53842_526_1_5411) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5431 ec53842_526_1_5411 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5401 Bool.false (nat_lit 19660799) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6790 s) (ec53842_526_1_6952 s) ec53842_526_1_3965 ec53842_526_1_4549 (ec53842_526_1_8812 s B b inst ec53842_526_1_1552 (ec53842_526_1_6790 s) (ec53842_526_1_8144 s b inst) (ec53842_526_1_9588 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_2869 (ec53842_526_1_6952 s) (ec53842_526_1_8740 s B b inst) (ec53842_526_1_9152 s B b inst)) (ec53842_526_1_8956 s))) (ec53842_526_1_8824 s B b inst ec53842_526_1_5387 Bool.false (nat_lit 49) (ec53842_526_1_8822 s B b inst (ec53842_526_1_6940 s) (ec53842_526_1_6915 s) ec53842_526_1_3925 ec53842_526_1_4547 (ec53842_526_1_8812 s B b inst ec53842_526_1_1399 (ec53842_526_1_6940 s) (ec53842_526_1_7978 s b inst) (ec53842_526_1_9599 s B b inst)) (ec53842_526_1_8826 s B b inst (ec53842_526_1_6772 s) ec53842_526_1_4496 (nat_lit 10) (ec53842_526_1_9362 s B b inst)) (ec53842_526_1_6883 s ec53842_526_1_540 ec53842_526_1_524 (ec53842_526_1_6940 s) (ec53842_526_1_6915 s) (ec53842_526_1_7014 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53842_526_1_6772 s) (nat_lit 10) ec53842_526_1_335 (ec53842_526_1_6772 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6913 s) (ec53842_526_1_6772 s) (ec53842_526_1_6913 s) (ec53842_526_1_6813 s ec53842_526_1_335 (ec53842_526_1_6913 s) ec53842_526_1_335 (ec53842_526_1_6913 s) (ec53842_526_1_6852 s) ec53842_526_1_475 (ec53842_526_1_6972 s)) (ec53842_526_1_6852 s))) ec53842_526_1_1834)))

private theorem ec53842_526_1_10104 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6053 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4944 ec53842_526_1_6053) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_4944 ec53842_526_1_6053 Bool.true Bool.false (ec53842_526_1_10084 s B b inst)

private theorem ec53842_526_1_10108 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8809 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6721 s) ec53842_526_1_512) (Nat.add ec53842_526_1_3322 ec53842_526_1_3299) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8825 s B b inst (ec53842_526_1_6721 s) ec53842_526_1_512 ec53842_526_1_3322 ec53842_526_1_3299 (ec53842_526_1_8808 s B b inst ec53842_526_1_90 (ec53842_526_1_6721 s) ec53842_526_1_901 (ec53842_526_1_9672 s B b inst)) (ec53842_526_1_9696 s B b inst)

private theorem ec53842_526_1_10122 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6207 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6036 ec53842_526_1_6207) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6036 ec53842_526_1_6207 Bool.false Bool.true (ec53842_526_1_10101 s B b inst)

private theorem ec53842_526_1_10159 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3434 ec53842_526_1_3595) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_3434 ec53842_526_1_3595 Bool.true Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_3309 Bool.true (nat_lit 237684487542793012574473420471664639) (ec53842_526_1_8817 s B b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3193 (ec53842_526_1_8818 s B b inst) (ec53842_526_1_9688 s B b inst) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8824 s B b inst ec53842_526_1_3496 Bool.false (nat_lit 19660849) (ec53842_526_1_8819 s B b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_3402 (ec53842_526_1_8818 s B b inst) (ec53842_526_1_8808 s B b inst ec53842_526_1_288 ec53842_526_1_513 (ec53842_526_1_7012 s) (ec53842_526_1_9663 s B b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))

private theorem ec53842_526_1_10175 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6162 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4921 ec53842_526_1_6162) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_4921 ec53842_526_1_6162 Bool.true Bool.true (ec53842_526_1_10159 s B b inst)

private theorem ec53842_526_1_10218 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4128 ec53842_526_1_5077) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_4128 ec53842_526_1_5077 (ec53842_526_1_8823 s B b inst (ec53842_526_1_6726 s) ec53842_526_1_4071 (nat_lit 65536) (ec53842_526_1_8812 s B b inst ec53842_526_1_1734 (ec53842_526_1_6726 s) (ec53842_526_1_8293 s b inst) (ec53842_526_1_9558 s B b inst))) (ec53842_526_1_9815 s B b inst)

private theorem ec53842_526_1_10222 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4128 ec53842_526_1_5077) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10218 s B b inst (ec53842_526_1_7802 s genericMarker)

private theorem ec53842_526_1_10224 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6790 s) (ec53842_526_1_6756 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5075 ec53842_526_1_3958) Bool.false :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9813 s B b inst (ec53842_526_1_8808 s B b inst ec53842_526_1_1552 (ec53842_526_1_6790 s) (ec53842_526_1_8144 s b inst) (ec53842_526_1_9588 s B b inst))

private theorem ec53842_526_1_10226 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5075 ec53842_526_1_3958) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10224 s B b inst (ec53842_526_1_7880 s genericMarker)

private theorem ec53842_526_1_10233 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 196607999999)) ec53842_526_1_5669) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5669 Bool.true (nat_lit 196607999999) (ec53842_526_1_10222 s genericMarker B b inst)

private theorem ec53842_526_1_10235 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 19660799)) ec53842_526_1_5633) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5633 Bool.false (nat_lit 19660799) (ec53842_526_1_10226 s genericMarker B b inst)

private theorem ec53842_526_1_10241 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6080 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5682 ec53842_526_1_6080) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5682 ec53842_526_1_6080 Bool.true Bool.true (ec53842_526_1_10233 s genericMarker B b inst)

private theorem ec53842_526_1_10325 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3410 ec53842_526_1_5042) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_3410 ec53842_526_1_5042 (ec53842_526_1_9673 s B b inst) (ec53842_526_1_9860 s B b inst)

private theorem ec53842_526_1_10326 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3410 ec53842_526_1_5042) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10325 s B b inst ec53842_526_1_6360

private theorem ec53842_526_1_10333 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 19660799)) ec53842_526_1_5529) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5529 Bool.true (nat_lit 19660799) (ec53842_526_1_10326 s B b inst)

private theorem ec53842_526_1_10343 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6011 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5557 ec53842_526_1_6011) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5557 ec53842_526_1_6011 Bool.true Bool.true (ec53842_526_1_10333 s B b inst)

private theorem ec53842_526_1_10351 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8064 s) (Nat.add ec53842_526_1_6061 ec53842_526_1_6157) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8085 s ec53842_526_1_6061 ec53842_526_1_6157 Bool.true Bool.true (ec53842_526_1_8085 s ec53842_526_1_4868 ec53842_526_1_5799 Bool.true Bool.true (ec53842_526_1_8085 s ec53842_526_1_4242 ec53842_526_1_2136 Bool.true Bool.true (ec53842_526_1_8080 s ec53842_526_1_4165 Bool.true (nat_lit 4) (ec53842_526_1_8084 s ec53842_526_1_3225 (ec53842_526_1_6523 s) ec53842_526_1_2309 ec53842_526_1_2752 (ec53842_526_1_8071 s ec53842_526_1_680 ec53842_526_1_3225 (ec53842_526_1_6986 s) (ec53842_526_1_9154 s)) (ec53842_526_1_9074 s) (ec53842_526_1_7518 s genericMarker))) (ec53842_526_1_8080 s ec53842_526_1_1980 Bool.true (nat_lit 95073795011072575931716222433361919) (ec53842_526_1_8084 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8064 s)) (ec53842_526_1_9265 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_526_1_8085 s ec53842_526_1_3692 ec53842_526_1_5497 Bool.true Bool.false (ec53842_526_1_8080 s ec53842_526_1_3569 Bool.true (nat_lit 262143) (ec53842_526_1_8084 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2010 ec53842_526_1_1990 (ec53842_526_1_8081 s ec53842_526_1_1638 ec53842_526_1_1944 (nat_lit 100) (ec53842_526_1_8071 s ec53842_526_1_167 ec53842_526_1_1638 ec53842_526_1_987 (ec53842_526_1_9222 s))) (ec53842_526_1_8108 s (nat_lit 70) (ec53842_526_1_9265 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)) (ec53842_526_1_8085 s ec53842_526_1_4581 ec53842_526_1_4244 Bool.false Bool.false (ec53842_526_1_8080 s ec53842_526_1_4511 Bool.false (nat_lit 5242879) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8064 s) (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_2836 ec53842_526_1_2968 (ec53842_526_1_8081 s (ec53842_526_1_6523 s) ec53842_526_1_2780 (nat_lit 25000) (ec53842_526_1_8071 s ec53842_526_1_1312 (ec53842_526_1_6523 s) (ec53842_526_1_7714 s) (ec53842_526_1_9020 s))) (ec53842_526_1_8079 s ec53842_526_1_1547 (ec53842_526_1_6717 s) (ec53842_526_1_7942 s) (ec53842_526_1_8075 s)) (ec53842_526_1_6968 s))) (ec53842_526_1_8080 s ec53842_526_1_4158 Bool.false (nat_lit 5242879) (ec53842_526_1_8087 s (ec53842_526_1_6634 s) (ec53842_526_1_6674 s) ec53842_526_1_2255 ec53842_526_1_2832 (ec53842_526_1_8071 s ec53842_526_1_386 (ec53842_526_1_6634 s) ec53842_526_1_4095 (ec53842_526_1_9178 s)) (ec53842_526_1_8090 s (ec53842_526_1_6523 s) ec53842_526_1_2752 (nat_lit 10000) (ec53842_526_1_9074 s)) (ec53842_526_1_6958 s)))))) (ec53842_526_1_9817 s genericMarker)

private theorem ec53842_526_1_10405 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6991 s) (ec53842_526_1_6820 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3560 ec53842_526_1_4791) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst (ec53842_526_1_6991 s) (ec53842_526_1_6820 s) ec53842_526_1_3560 ec53842_526_1_4791 (ec53842_526_1_8823 s B b inst (ec53842_526_1_6862 s) ec53842_526_1_3494 (nat_lit 65536) (ec53842_526_1_8812 s B b inst ec53842_526_1_494 (ec53842_526_1_6862 s) (ec53842_526_1_7211 s) (ec53842_526_1_9654 s B b inst))) (ec53842_526_1_10108 s B b inst)

private theorem ec53842_526_1_10406 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_3560 ec53842_526_1_4791) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10405 s B b inst (ec53842_526_1_7552 s)

private theorem ec53842_526_1_10415 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 299)) ec53842_526_1_5424) Bool.true :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5424 Bool.true (nat_lit 299) (ec53842_526_1_10406 s B b inst)

private theorem ec53842_526_1_10422 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_5651 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5450 ec53842_526_1_5651) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5450 ec53842_526_1_5651 Bool.true Bool.false (ec53842_526_1_10415 s B b inst)

private theorem ec53842_526_1_10440 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_7043 s) (ec53842_526_1_6717 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 380295180044290304077334745635880980) ec53842_526_1_1697 (ec53842_526_1_8034 s) (Nat.add ec53842_526_1_6061 ec53842_526_1_6157) (ec53842_526_1_7043 s) (ec53842_526_1_6717 s) (Nat.add ec53842_526_1_2511 ec53842_526_1_2011) (ec53842_526_1_1718 ec53842_526_1_1547) (ec53842_526_1_8083 s (ec53842_526_1_6952 s) ec53842_526_1_1762 ec53842_526_1_2511 ec53842_526_1_2011 (ec53842_526_1_8079 s ec53842_526_1_850 (ec53842_526_1_6952 s) (ec53842_526_1_7213 s) (ec53842_526_1_9128 s)) (ec53842_526_1_8090 s ec53842_526_1_1638 ec53842_526_1_1909 (nat_lit 5) (ec53842_526_1_8079 s ec53842_526_1_167 ec53842_526_1_1638 ec53842_526_1_987 (ec53842_526_1_9222 s)))) (ec53842_526_1_8071 s ec53842_526_1_1547 (ec53842_526_1_6717 s) (ec53842_526_1_7942 s) (ec53842_526_1_8075 s)) (nat_lit 5242879) (@Eq.refl Bool Bool.true) (ec53842_526_1_10351 s genericMarker)

private theorem ec53842_526_1_10444 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6537 s) (ec53842_526_1_6924 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6537 s) (ec53842_526_1_6924 s)) (ec53842_526_1_6717 s) (ec53842_526_1_7043 s) (ec53842_526_1_202 (nat_lit 5) (ec53842_526_1_6537 s) (ec53842_526_1_6772 s) (ec53842_526_1_7642 s genericMarker)) (ec53842_526_1_10440 s genericMarker)

private theorem ec53842_526_1_10445 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6924 s) (ec53842_526_1_6537 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6537 s) (ec53842_526_1_6924 s) (ec53842_526_1_10444 s genericMarker)

private theorem ec53842_526_1_10529 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5250 ec53842_526_1_5755) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5250 ec53842_526_1_5755 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5214 Bool.false (nat_lit 19660799) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6674 s) (ec53842_526_1_6634 s) ec53842_526_1_4097 ec53842_526_1_3712 (ec53842_526_1_8823 s B b inst (ec53842_526_1_6523 s) ec53842_526_1_4049 (nat_lit 10000) (ec53842_526_1_8812 s B b inst ec53842_526_1_1664 (ec53842_526_1_6523 s) (ec53842_526_1_8225 s b inst) (ec53842_526_1_9575 s B b inst))) (ec53842_526_1_8808 s B b inst ec53842_526_1_1154 (ec53842_526_1_6634 s) (ec53842_526_1_7681 s) (ec53842_526_1_9623 s B b inst)) (ec53842_526_1_6958 s))) (ec53842_526_1_10031 s B b inst)

private theorem ec53842_526_1_10555 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4944 ec53842_526_1_6053) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10104 s B b inst (ec53842_526_1_9770 s B b inst)

private theorem ec53842_526_1_10565 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4560 ec53842_526_1_4430) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8817 s B b inst (ec53842_526_1_6924 s) (ec53842_526_1_6537 s) ec53842_526_1_4560 ec53842_526_1_4430 (ec53842_526_1_8823 s B b inst (ec53842_526_1_6772 s) ec53842_526_1_4495 (nat_lit 32) (ec53842_526_1_8812 s B b inst ec53842_526_1_2786 (ec53842_526_1_6772 s) (ec53842_526_1_8705 s B b inst) (ec53842_526_1_9272 s B b inst))) (ec53842_526_1_9431 s B b inst) (ec53842_526_1_10445 s genericMarker)

private theorem ec53842_526_1_10571 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_526_1_5550) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst ec53842_526_1_5550 Bool.true (nat_lit 24) (ec53842_526_1_10565 s genericMarker B b inst)

private theorem ec53842_526_1_10696 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5346 ec53842_526_1_6078) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_5346 ec53842_526_1_6078 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5319 Bool.false (nat_lit 19660799) (ec53842_526_1_8822 s B b inst (ec53842_526_1_6952 s) (ec53842_526_1_6862 s) ec53842_526_1_4561 ec53842_526_1_3455 (ec53842_526_1_8812 s B b inst ec53842_526_1_2869 (ec53842_526_1_6952 s) (ec53842_526_1_8740 s B b inst) (ec53842_526_1_9152 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_494 (ec53842_526_1_6862 s) (ec53842_526_1_7211 s) (ec53842_526_1_9654 s B b inst)) (ec53842_526_1_6944 s (ec53842_526_1_6721 s) (ec53842_526_1_8141 s)))) (ec53842_526_1_10529 s B b inst)

private theorem ec53842_526_1_10764 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5450 ec53842_526_1_5651) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10422 s B b inst (ec53842_526_1_10235 s genericMarker B b inst)

private theorem ec53842_526_1_10778 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5130 ec53842_526_1_5575) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9996 s genericMarker B b inst (ec53842_526_1_10571 s genericMarker B b inst)

private theorem ec53842_526_1_10784 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_4921 ec53842_526_1_6162) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10175 s B b inst (ec53842_526_1_10555 s B b inst)

private theorem ec53842_526_1_10788 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6229 ec53842_526_1_6298) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6229 ec53842_526_1_6298 Bool.true Bool.false (ec53842_526_1_10784 s B b inst)

private theorem ec53842_526_1_10810 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6045 ec53842_526_1_6198) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6045 ec53842_526_1_6198 Bool.false Bool.false (ec53842_526_1_8814 s B b inst ec53842_526_1_5598 ec53842_526_1_5328 Bool.false Bool.false (ec53842_526_1_8824 s B b inst ec53842_526_1_5584 Bool.false (nat_lit 299) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6728 s) (ec53842_526_1_6772 s) ec53842_526_1_4620 ec53842_526_1_4496 (ec53842_526_1_8812 s B b inst ec53842_526_1_3015 (ec53842_526_1_6728 s) (ec53842_526_1_8761 s B b inst) (ec53842_526_1_8813 s B b inst)) (ec53842_526_1_9362 s B b inst) (ec53842_526_1_7234 s))) (ec53842_526_1_8824 s B b inst ec53842_526_1_5303 Bool.false (nat_lit 299) (ec53842_526_1_8819 s B b inst (ec53842_526_1_6721 s) (ec53842_526_1_6728 s) ec53842_526_1_3335 ec53842_526_1_4594 (ec53842_526_1_8812 s B b inst ec53842_526_1_90 (ec53842_526_1_6721 s) ec53842_526_1_901 (ec53842_526_1_9672 s B b inst)) (ec53842_526_1_8808 s B b inst ec53842_526_1_3015 (ec53842_526_1_6728 s) (ec53842_526_1_8761 s B b inst) (ec53842_526_1_8813 s B b inst)) (ec53842_526_1_6617 s)))) (ec53842_526_1_10696 s B b inst)

private theorem ec53842_526_1_10865 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5682 ec53842_526_1_6080) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10241 s genericMarker B b inst (ec53842_526_1_10764 s genericMarker B b inst)

private theorem ec53842_526_1_10868 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6188 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6227 ec53842_526_1_6188) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6227 ec53842_526_1_6188 Bool.true Bool.true (ec53842_526_1_10865 s genericMarker B b inst)

private theorem ec53842_526_1_10904 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_5557 ec53842_526_1_6011) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10343 s B b inst (ec53842_526_1_10778 s genericMarker B b inst)

private theorem ec53842_526_1_10987 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6229 ec53842_526_1_6298) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10788 s B b inst (ec53842_526_1_10810 s B b inst)

private theorem ec53842_526_1_10988 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) ec53842_526_1_6367 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6346 ec53842_526_1_6367) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst ec53842_526_1_6346 ec53842_526_1_6367 Bool.true Bool.true (ec53842_526_1_10987 s B b inst)

private theorem ec53842_526_1_11012 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add ec53842_526_1_6227 ec53842_526_1_6188) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10868 s genericMarker B b inst (ec53842_526_1_10904 s genericMarker B b inst)

private theorem ec53842_526_1_11196 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7568 s B

private theorem ec53842_526_1_11197 :
    ∀ (s : Nat) (B y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7607 s B

private theorem ec53842_526_1_11198 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7576 s B

private theorem ec53842_526_1_11199 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_464 (ec53842_526_1_7562 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7579 s B

private theorem ec53842_526_1_11200 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7578 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7586 s B

private theorem ec53842_526_1_11201 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7578 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7597 s B

private theorem ec53842_526_1_11203 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_6517 B hB

private theorem ec53842_526_1_11204 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_94 (ec53842_526_1_7099 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8591 s B

private theorem ec53842_526_1_11205 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7562 s B) ec53842_526_1_186 (ec53842_526_1_7460 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8182 s B

private theorem ec53842_526_1_11209 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LT.lt Real Real.instLT (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6772 s) → @LE.le Real Real.instLE (ec53842_526_1_6772 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6519 b inst) → @LE.le Real Real.instLE (ec53842_526_1_6519 b inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6772 s) (ec53842_526_1_6519 b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6772 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6519 b inst)))))))))))))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_7149 s b inst

private theorem ec53842_526_1_11210 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) ec53842_526_1_952 (ec53842_526_1_7610 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9271 s b inst

private theorem ec53842_526_1_11211 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1766 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8266 s b inst

private theorem ec53842_526_1_11212 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8299 s b inst

private theorem ec53842_526_1_11213 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8267 s b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8308 s b inst

private theorem ec53842_526_1_11214 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_7667 s B hB

private theorem ec53842_526_1_11215 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1766 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8277 s b inst

private theorem ec53842_526_1_11216 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8267 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8305 s b inst

private theorem ec53842_526_1_11220 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3103 d) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8808 s B b inst

private theorem ec53842_526_1_11221 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2336 (ec53842_526_1_8616 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9512 s B b inst

private theorem ec53842_526_1_11222 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8814 s B b inst

private theorem ec53842_526_1_11223 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) ec53842_526_1_2042 (ec53842_526_1_8551 s B b inst) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9546 s B b inst

private theorem ec53842_526_1_11224 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8809 s B b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8824 s B b inst

private theorem ec53842_526_1_11225 :
    ∀ (s : Nat) (B : Real) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3103 d) :=
  fun (s : Nat) (B : Real) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8812 s B b inst

private theorem ec53842_526_1_11227 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Not (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_11217 s b inst)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (h : Not (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B))) ↦ ec53842_526_1_6925 s B (ec53842_526_1_11217 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_526_1_11217 s b inst) (ec53842_526_1_6802 s B) h) (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_11228 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → Not (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) (h : Not (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 475337283820580319851995025794662800) ec53842_526_1_1766 (ec53842_526_1_8254 s b inst) (Nat.add ec53842_526_1_6168 ec53842_526_1_6262) (ec53842_526_1_10038 s b inst inst_1 hb (ec53842_526_1_9890 s genericMarker b inst (ec53842_526_1_11213 s b inst ec53842_526_1_5030 ec53842_526_1_5687 Bool.false Bool.true (ec53842_526_1_11212 s b inst ec53842_526_1_4956 Bool.false (nat_lit 6553599) (ec53842_526_1_8295 s b inst (ec53842_526_1_11218 s b inst) (ec53842_526_1_7023 s (ec53842_526_1_11202 b inst)) ec53842_526_1_2502 ec53842_526_1_4286 (ec53842_526_1_11211 s b inst ec53842_526_1_672 (ec53842_526_1_11218 s b inst) (ec53842_526_1_6974 s) (ec53842_526_1_11210 s b inst)) (ec53842_526_1_11216 s b inst (ec53842_526_1_6952 s) (ec53842_526_1_11202 b inst) ec53842_526_1_2790 ec53842_526_1_2652 (ec53842_526_1_11215 s b inst ec53842_526_1_1127 (ec53842_526_1_6952 s) (ec53842_526_1_7715 s b inst) (ec53842_526_1_9185 s b inst)) (ec53842_526_1_11215 s b inst ec53842_526_1_952 (ec53842_526_1_11202 b inst) (ec53842_526_1_7610 s b inst) (ec53842_526_1_9228 s b inst))) ((ec53842_526_1_11209 s b inst).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_526_1_11209 s b inst).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6772 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6772 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11206 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6699 b inst) (ec53842_526_1_6772 s)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6573 b inst)).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11208 s b inst) (ec53842_526_1_11206 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11191 s B) (ec53842_526_1_11208 s b inst) (ec53842_526_1_656 (ec53842_526_1_7562 s B) ec53842_526_1_4027 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11191 s B) (nat_lit 0) ec53842_526_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_11194 s B)) (ec53842_526_1_11196 s B (nat_lit 1) (ec53842_526_1_11191 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_11204 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_526_1_11200 s B ec53842_526_1_1094 ec53842_526_1_3452 Bool.false Bool.false (ec53842_526_1_11197 s B (ec53842_526_1_6760 s) (nat_lit 0) ec53842_526_1_953 (ec53842_526_1_11201 s B) (ec53842_526_1_11198 s B ec53842_526_1_94 (ec53842_526_1_6760 s) (ec53842_526_1_11192 s B) (ec53842_526_1_11205 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) (ec53842_526_1_6746 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_6760 s) (ec53842_526_1_6537 s) (ec53842_526_1_6623 s)))) (ec53842_526_1_11200 s B ec53842_526_1_1298 ec53842_526_1_2590 Bool.false Bool.false (ec53842_526_1_11197 s B (ec53842_526_1_6445 B) (nat_lit 0) ec53842_526_1_1202 (ec53842_526_1_11201 s B) (ec53842_526_1_11198 s B ec53842_526_1_186 (ec53842_526_1_6445 B) (ec53842_526_1_11195 s B) (ec53842_526_1_11199 s B)) (ec53842_526_1_758 (ec53842_526_1_6445 B) ec53842_526_1_1037 (ec53842_526_1_11203 B hB))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_11194 s B) (ec53842_526_1_11193 s B) (ec53842_526_1_11191 s B) ec53842_526_1_1870 ec53842_526_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_11194 s B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_877 ec53842_526_1_1200 (ec53842_526_1_11196 s B ec53842_526_1_94 (ec53842_526_1_6760 s) (ec53842_526_1_11192 s B) (ec53842_526_1_11205 s B)) (ec53842_526_1_11196 s B ec53842_526_1_186 (ec53842_526_1_6445 B) (ec53842_526_1_11195 s B) (ec53842_526_1_11199 s B))) (ec53842_526_1_11198 s B (nat_lit 1) (ec53842_526_1_11191 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_11204 s B)) (ec53842_526_1_11214 s B hB))))) (ec53842_526_1_11227 s B hB b inst h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_526_1_11208 s b inst) (ec53842_526_1_11206 s b inst) (ec53842_526_1_7177 s b inst))))) (ec53842_526_1_7604 b inst inst_1))))) (ec53842_526_1_11213 s b inst ec53842_526_1_4301 ec53842_526_1_5052 Bool.true Bool.false (ec53842_526_1_11212 s b inst ec53842_526_1_4198 Bool.true (nat_lit 6442021447270399) (ec53842_526_1_8315 s b inst ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2102 ec53842_526_1_3074 (ec53842_526_1_8310 s b inst ec53842_526_1_335 ec53842_526_1_1937 (nat_lit 18446744073709551616) (ec53842_526_1_11211 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475337283820580319851995025794662800)) (ec53842_526_1_9364 s b inst))) (ec53842_526_1_11215 s b inst ec53842_526_1_1542 (ec53842_526_1_6726 s) (ec53842_526_1_8082 s b inst) (ec53842_526_1_8927 s b inst)) (ec53842_526_1_9341 s genericMarker))) (ec53842_526_1_11212 s b inst ec53842_526_1_4998 Bool.false (nat_lit 6553599) (ec53842_526_1_8314 s b inst (ec53842_526_1_6717 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_11218 s b inst) ec53842_526_1_1796) ec53842_526_1_3170 ec53842_526_1_3973 (ec53842_526_1_11211 s b inst ec53842_526_1_1683 (ec53842_526_1_6717 s) (ec53842_526_1_8184 s b inst) (ec53842_526_1_8276 s b inst)) (ec53842_526_1_11216 s b inst (ec53842_526_1_11218 s b inst) ec53842_526_1_1796 ec53842_526_1_2485 ec53842_526_1_2241 (ec53842_526_1_11215 s b inst ec53842_526_1_672 (ec53842_526_1_11218 s b inst) (ec53842_526_1_6974 s) (ec53842_526_1_11210 s b inst)) (ec53842_526_1_8302 s b inst ec53842_526_1_1638 ec53842_526_1_2112 (nat_lit 1) (ec53842_526_1_9365 s b inst))) (ec53842_526_1_6552 s (ec53842_526_1_11219 s b inst) (ec53842_526_1_7642 s genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 950737950171172051174067798566509800) ec53842_526_1_3103 (ec53842_526_1_8786 s B b inst) (Nat.add ec53842_526_1_6346 ec53842_526_1_6367) (ec53842_526_1_6537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_11219 s b inst)) ec53842_526_1_4430 (Nat.mul (nat_lit 2) ec53842_526_1_3809) (ec53842_526_1_9431 s B b inst) (ec53842_526_1_8823 s B b inst (ec53842_526_1_11219 s b inst) ec53842_526_1_3809 (nat_lit 2) (ec53842_526_1_11225 s B b inst ec53842_526_1_1292 (ec53842_526_1_11219 s b inst) (ec53842_526_1_7819 s) (ec53842_526_1_9612 s B b inst))) (nat_lit 24) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10988 s B b inst (ec53842_526_1_11222 s B b inst ec53842_526_1_6304 ec53842_526_1_6319 Bool.true Bool.true (ec53842_526_1_10122 s B b inst (ec53842_526_1_11222 s B b inst ec53842_526_1_5230 ec53842_526_1_6122 Bool.false Bool.true (ec53842_526_1_11224 s B b inst ec53842_526_1_5202 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8809 s B b inst) ec53842_526_1_513 (ec53842_526_1_6445 B) ec53842_526_1_3410 ec53842_526_1_4256 (ec53842_526_1_9673 s B b inst) (ec53842_526_1_11220 s B b inst ec53842_526_1_2203 (ec53842_526_1_6445 B) (ec53842_526_1_11226 s B b inst) (ec53842_526_1_11221 s B b inst)) (ec53842_526_1_11203 B hB))) (ec53842_526_1_11222 s B b inst ec53842_526_1_5413 ec53842_526_1_5814 Bool.true Bool.false (ec53842_526_1_11224 s B b inst ec53842_526_1_5393 Bool.true (nat_lit 49) (ec53842_526_1_8817 s B b inst (ec53842_526_1_11191 s B) (ec53842_526_1_11208 s b inst) ec53842_526_1_4150 ec53842_526_1_4318 (ec53842_526_1_11225 s B b inst ec53842_526_1_1940 (ec53842_526_1_11191 s B) (ec53842_526_1_11207 s b inst) (ec53842_526_1_11223 s B b inst)) (ec53842_526_1_11220 s B b inst ec53842_526_1_2336 (ec53842_526_1_11208 s b inst) (ec53842_526_1_8616 s B b inst) (ec53842_526_1_9480 s B b inst)) (ec53842_526_1_11227 s B hB b inst h))) (ec53842_526_1_11224 s B b inst ec53842_526_1_5801 Bool.false (nat_lit 49) (ec53842_526_1_8819 s B b inst (ec53842_526_1_11193 s B) (ec53842_526_1_11191 s B) ec53842_526_1_5395 ec53842_526_1_4160 (ec53842_526_1_8815 s B b inst (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_4208 ec53842_526_1_4278 (ec53842_526_1_11225 s B b inst ec53842_526_1_2042 (ec53842_526_1_6760 s) (ec53842_526_1_8551 s B b inst) (ec53842_526_1_9531 s B b inst)) (ec53842_526_1_11225 s B b inst ec53842_526_1_2203 (ec53842_526_1_6445 B) (ec53842_526_1_11226 s B b inst) (ec53842_526_1_11221 s B b inst))) (ec53842_526_1_11220 s B b inst ec53842_526_1_1940 (ec53842_526_1_11191 s B) (ec53842_526_1_11207 s b inst) (ec53842_526_1_11223 s B b inst)) (ec53842_526_1_11214 s B hB)))))) (ec53842_526_1_11012 s genericMarker B b inst))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11229 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Classical.byContradiction (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B)) (ec53842_526_1_11228 s genericMarker B hB b inst inst_1 hb)

private theorem ec53842_526_1_11230 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7162 s p B b inst (ec53842_526_1_6550 s p B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Eq.mpr (ec53842_526_1_7162 s p B b inst (ec53842_526_1_6550 s p B)) (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B)) (@id (@Eq Prop (ec53842_526_1_7162 s p B b inst (ec53842_526_1_6550 s p B)) (ec53842_526_1_7112 s b inst (ec53842_526_1_6802 s B))) (@ec53842_526_1_117 (ec53842_526_1_7162 s p B b inst) (ec53842_526_1_7112 s b inst) (ec53842_526_1_6550 s p B) (ec53842_526_1_6802 s B) (@ec53842_526_1_178 (ec53842_526_1_7131 s p B b inst) (ec53842_526_1_7060 s b inst) ec53842_526_1_16 (ec53842_526_1_7786 s p B (ec53842_526_1_6573 b inst))) (ec53842_526_1_6441 s B))) (ec53842_526_1_11229 s genericMarker B hB b inst inst_1 hb)

private theorem ec53842_526_1_11395 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @OAI.NumberTheory.Transcendence.Mobile.Config.Valid (ec53842_526_1_6534 s p B) b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11322_s841 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11230 s genericMarker p B hB b inst inst_1 hb)

private theorem ec53842_526_1_11396_s841_oai :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Mobile.Config.ValidAmp (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) (OAI.NumberTheory.Transcendence.LoopD.ampU s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))))) (OAI.NumberTheory.Transcendence.Mobile.Config.goodPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B))) (OAI.NumberTheory.Transcendence.LoopD.hcap s B) → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s))) (Real.exp (@Nat.cast Real Real.instNatCast s)) → @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@Nat.cast Real Real.instNatCast s)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)))) (OAI.NumberTheory.Transcendence.LoopD.overhead s B) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s)) (OAI.NumberTheory.Transcendence.Mobile.Config.planeCount (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @OAI.NumberTheory.Transcendence.LoopD.WorldBounds.mk s p B b inst (ec53842_526_1_11395 s genericMarker p hp B hB b inst inst_1 hb)

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11396_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11396_s841_oai
