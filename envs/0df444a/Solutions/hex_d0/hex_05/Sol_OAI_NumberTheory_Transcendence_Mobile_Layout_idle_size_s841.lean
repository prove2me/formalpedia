-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:50:08.549113+00:00
-- url     : https://prove2.me/submissions/096f9bb5-f8c5-4519-8fda-9683ceea3547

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
import Definitions.hex_cc.hex_24.Def_OAIQ841OZ009
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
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
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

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

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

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
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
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

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

end

theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm
theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Cuts
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large_s841, e.valid.k_ge, e.ellScale_s841.2.2, e.valid.b_pos, e.valid.b_le⟩

private theorem ec99905_1511_1_12 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_1511_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_12 e ec_h0).2

private theorem ec99905_1511_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_12 e ec_h0).1

private theorem ec99905_1511_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_17 e ec_h0).1

private theorem ec99905_1511_1_21 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_17 e ec_h0).2

private theorem ec99905_1511_1_22 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_8 e))) (ec99905_1511_1_8 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_1511_1_8 e)).2

private theorem ec99905_1511_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_21 e ec_h0).2

private theorem ec99905_1511_1_26 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_1511_1_39 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec99905_1511_1_36 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_1511_1_36) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_1511_1_36) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_1511_1_36

private theorem ec99905_1511_1_71 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_41 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LE.le Real Real.instLE (ec99905_1511_1_41 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_1511_1_41 e)

private theorem ec99905_1511_1_78 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_70 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_70 e)

private theorem ec99905_1511_1_79 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_1511_1_63 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_1511_1_63 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_1511_1_63

private theorem ec99905_1511_1_84 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Mobile.Config.Valid.n_ge (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)

private theorem ec99905_1511_1_85 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_1511_1_70 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_70 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_70 e)

private theorem ec99905_1511_1_89 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_68 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_68 e)

private theorem ec99905_1511_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) c) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_1511_1_72 e)

private theorem ec99905_1511_1_92 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) c) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_72 e)

private theorem ec99905_1511_1_94 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_72 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_72 e)

private theorem ec99905_1511_1_96 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec99905_1511_1_9 e) (ec99905_1511_1_32 e))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_9 e)) (ec99905_1511_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_1511_1_9 e) (ec99905_1511_1_32 e)

private theorem ec99905_1511_1_103 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_74 → @LT.lt Real Real.instLT ec99905_1511_1_74 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_74

private theorem ec99905_1511_1_104 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_1511_1_68 e)

private theorem ec99905_1511_1_118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LT.lt Real Real.instLT (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LE.le Real Real.instLE (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LE.le Real Real.instLE (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LE.le Real Real.instLE (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_8 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_8 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)

private theorem ec99905_1511_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_45 e) (ec99905_1511_1_32 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_32 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_45 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_1511_1_45 e) (ec99905_1511_1_32 e)).2.2.1

private theorem ec99905_1511_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) ec99905_1511_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) ec99905_1511_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1511_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_41 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LE.le Real Real.instLE (ec99905_1511_1_41 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) ec99905_1511_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_71 e ec99905_1511_1_30 ((by decide +kernel))).2

private theorem ec99905_1511_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_156 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_156 e))) (ec99905_1511_1_156 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_1511_1_156 e)

private theorem ec99905_1511_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) ec99905_1511_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1511_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_41 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_158 e).2.1

private theorem ec99905_1511_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_156 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_168 e).1

private theorem ec99905_1511_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LE.le Real Real.instLE (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_70 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_70 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_104 e (ec99905_1511_1_70 e)

private theorem ec99905_1511_1_183 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1511_1_179)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_1511_1_179)) ec99905_1511_1_179) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_1511_1_179

private theorem ec99905_1511_1_185 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1511_1_179) :=
  ec99905_1511_1_183.1

private theorem ec99905_1511_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_190 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_1511_1_190 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_1511_1_190 e)

private theorem ec99905_1511_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_212 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_212 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_212 e)

private theorem ec99905_1511_1_219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_204 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_204 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_204 e)

private theorem ec99905_1511_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_202 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_202 e))) (ec99905_1511_1_202 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_1511_1_202 e)

private theorem ec99905_1511_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_210 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_210 e))) (ec99905_1511_1_210 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_1511_1_210 e)

private theorem ec99905_1511_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_1511_1_212 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_212 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_212 e)

private theorem ec99905_1511_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_210 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_222 e).1

private theorem ec99905_1511_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_202 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_221 e).1

private theorem ec99905_1511_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_210 e))) (ec99905_1511_1_210 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_222 e).2

private theorem ec99905_1511_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec99905_1511_1_184 e) (ec99905_1511_1_32 e))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_184 e)) (ec99905_1511_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_1511_1_184 e) (ec99905_1511_1_32 e)

private theorem ec99905_1511_1_274 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_74 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_1511_1_74 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_1511_1_74 ec99905_1511_1_40 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_1511_1_36))

private theorem ec99905_1511_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LE.le Real Real.instLE (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_239 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_239 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_104 e (ec99905_1511_1_239 e)

private theorem ec99905_1511_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec99905_1511_1_292 e)) (ec99905_1511_1_292 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_1511_1_292 e)

private theorem ec99905_1511_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_310 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_310 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_310 e)

private theorem ec99905_1511_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

private theorem ec99905_1511_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

private theorem ec99905_1511_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) ec99905_1511_1_48 (ec99905_1511_1_281 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

private theorem ec99905_1511_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

private theorem ec99905_1511_1_332 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300

private theorem ec99905_1511_1_333 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300

private theorem ec99905_1511_1_334 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 ec99905_1511_1_33 ec99905_1511_1_300 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300

private theorem ec99905_1511_1_338 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1511_1_331 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1511_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_1511_1_331

private theorem ec99905_1511_1_341 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1511_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1511_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_1511_1_331

private theorem ec99905_1511_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_41 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_182 (ec99905_1511_1_41 e) ec99905_1511_1_185 (ec99905_1511_1_18 e ec_h0)

private theorem ec99905_1511_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_1511_1_368 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_368 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_368 e)

private theorem ec99905_1511_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_368 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_368 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_368 e)

private theorem ec99905_1511_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_204 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_212 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_1511_1_204 e) (ec99905_1511_1_212 e) (ec99905_1511_1_96 e)

private theorem ec99905_1511_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_220 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_1511_1_220 e) (ec99905_1511_1_42 e) (ec99905_1511_1_20 e ec_h0) (ec99905_1511_1_226 e)

private theorem ec99905_1511_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_56 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

private theorem ec99905_1511_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

private theorem ec99905_1511_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_56 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

private theorem ec99905_1511_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) ec99905_1511_1_56 (ec99905_1511_1_385 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

private theorem ec99905_1511_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1511_1_396 e)

private theorem ec99905_1511_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_68 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_103 (ec99905_1511_1_68 e) ec99905_1511_1_274 (ec99905_1511_1_39 (ec99905_1511_1_32 e) (ec99905_1511_1_23 e ec_h0).1).1

private theorem ec99905_1511_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec99905_1511_1_184 e) (ec99905_1511_1_355 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_184 e)) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_355 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_1511_1_184 e) (ec99905_1511_1_355 e)

private theorem ec99905_1511_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @Eq Real (ec99905_1511_1_425 e) y → @Eq Real y (ec99905_1511_1_425 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_425 e)

private theorem ec99905_1511_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec99905_1511_1_302 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_309 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_302 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_1511_1_309 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_302 e) → @LE.le Real Real.instLE (ec99905_1511_1_302 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_309 e) → @LE.le Real Real.instLE (ec99905_1511_1_309 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_302 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_309 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_302 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_309 e)))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)).2.2.2.2.2.2

private theorem ec99905_1511_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y z : Real), @Eq Real (ec99905_1511_1_425 e) y → @Eq Real y z → @Eq Real (ec99905_1511_1_425 e) z :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec99905_1511_1_425 e)

private theorem ec99905_1511_1_446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_118 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_220 e) (ec99905_1511_1_42 e) (ec99905_1511_1_226 e) (ec99905_1511_1_20 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 (ec99905_1511_1_8 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_1511_1_21 e ec_h0).1)

private theorem ec99905_1511_1_462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

private theorem ec99905_1511_1_463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_76 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

private theorem ec99905_1511_1_465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_76 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

private theorem ec99905_1511_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) ec99905_1511_1_76 (ec99905_1511_1_440 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

private theorem ec99905_1511_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_8 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_118 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_1511_1_446 e ec_h0)

private theorem ec99905_1511_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) ec99905_1511_1_91 (ec99905_1511_1_482 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

private theorem ec99905_1511_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

private theorem ec99905_1511_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_91 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

private theorem ec99905_1511_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_91 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

private theorem ec99905_1511_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) ec99905_1511_1_34 (ec99905_1511_1_180 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_330 e ec99905_1511_1_34 (ec99905_1511_1_70 e) (ec99905_1511_1_180 e) (ec99905_1511_1_328 e)

private theorem ec99905_1511_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_487 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_487 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_487 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1511_1_487 e)

private theorem ec99905_1511_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_487 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_487 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_487 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_1511_1_487 e)

private theorem ec99905_1511_1_498 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 ec99905_1511_1_15 ec99905_1511_1_116 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 ec99905_1511_1_15 ec99905_1511_1_193 ec99905_1511_1_116 ec99905_1511_1_334

private theorem ec99905_1511_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) ec99905_1511_1_13 (ec99905_1511_1_110 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_330 e ec99905_1511_1_13 (ec99905_1511_1_8 e) (ec99905_1511_1_110 e) (ec99905_1511_1_493 e)

private theorem ec99905_1511_1_518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) ec99905_1511_1_29 (ec99905_1511_1_312 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_394 e ec99905_1511_1_29 (ec99905_1511_1_65 e) (ec99905_1511_1_312 e) (ec99905_1511_1_398 e)

private theorem ec99905_1511_1_520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_145 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

private theorem ec99905_1511_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_145 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

private theorem ec99905_1511_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

private theorem ec99905_1511_1_524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_145 (ec99905_1511_1_514 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

private theorem ec99905_1511_1_525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_212 e) ec99905_1511_1_40) (ec99905_1511_1_378 e)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_212 e) (ec99905_1511_1_378 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_212 e) ec99905_1511_1_40 (ec99905_1511_1_378 e) (ec99905_1511_1_378 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_1511_1_378 e))

private theorem ec99905_1511_1_546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) ec99905_1511_1_47 ec99905_1511_1_370 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_462 e ec99905_1511_1_47 (ec99905_1511_1_233 e) ec99905_1511_1_370 (ec99905_1511_1_466 e)

private theorem ec99905_1511_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) ec99905_1511_1_0 ec99905_1511_1_120 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_394 e ec99905_1511_1_0 (ec99905_1511_1_233 e) ec99905_1511_1_120 (ec99905_1511_1_518 e)

private theorem ec99905_1511_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_70 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_241 e) (ec99905_1511_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_202 e) (ec99905_1511_1_241 e) ((ec99905_1511_1_71 e ec99905_1511_1_25 ((by decide +kernel))).2.1 (ec99905_1511_1_369 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_1511_1_241 e) (ec99905_1511_1_202 e) (ec99905_1511_1_221 e).2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_1511_1_217 e) (ec99905_1511_1_45 e) (ec99905_1511_1_84 e) (ec99905_1511_1_227 e))

private theorem ec99905_1511_1_555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) ec99905_1511_1_54 (ec99905_1511_1_453 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_490 e ec99905_1511_1_54 (ec99905_1511_1_70 e) (ec99905_1511_1_453 e) (ec99905_1511_1_489 e)

private theorem ec99905_1511_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_171 e).1 (ec99905_1511_1_402 e ec_h0) (ec99905_1511_1_549 e ec_h0)

private theorem ec99905_1511_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) ec99905_1511_1_31 ec99905_1511_1_223 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_462 e ec99905_1511_1_31 ec99905_1511_1_193 ec99905_1511_1_223 (ec99905_1511_1_546 e)

private theorem ec99905_1511_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

private theorem ec99905_1511_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_257 (ec99905_1511_1_566 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

private theorem ec99905_1511_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

private theorem ec99905_1511_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_257 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

private theorem ec99905_1511_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (ec99905_1511_1_107 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_107 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_573 e (ec99905_1511_1_107 e)

private theorem ec99905_1511_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) ec99905_1511_1_16 ec99905_1511_1_123 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_462 e ec99905_1511_1_16 ec99905_1511_1_58 ec99905_1511_1_123 (ec99905_1511_1_561 e)

private theorem ec99905_1511_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) ec99905_1511_1_27 (ec99905_1511_1_390 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_490 e ec99905_1511_1_27 (ec99905_1511_1_213 e) (ec99905_1511_1_390 e) (ec99905_1511_1_555 e)

private theorem ec99905_1511_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_130 (ec99905_1511_1_510 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_130 (ec99905_1511_1_64 e) (ec99905_1511_1_510 e) (ec99905_1511_1_524 e)

private theorem ec99905_1511_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) ec99905_1511_1_40 ec99905_1511_1_264 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_1511_1_40) (Nat.mul n ec99905_1511_1_264) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_576 e ec99905_1511_1_40 ec99905_1511_1_264

private theorem ec99905_1511_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)) ec99905_1511_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_76 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_465 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_1511_1_585 e)

private theorem ec99905_1511_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

private theorem ec99905_1511_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_249 (ec99905_1511_1_592 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

private theorem ec99905_1511_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

private theorem ec99905_1511_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

private theorem ec99905_1511_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) ec99905_1511_1_7 (ec99905_1511_1_261 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_490 e ec99905_1511_1_7 (ec99905_1511_1_240 e) (ec99905_1511_1_261 e) (ec99905_1511_1_586 e)

private theorem ec99905_1511_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_115 (ec99905_1511_1_488 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_115 (ec99905_1511_1_174 e) (ec99905_1511_1_488 e) (ec99905_1511_1_587 e)

private theorem ec99905_1511_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_93 (ec99905_1511_1_435 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_93 (ec99905_1511_1_210 e) (ec99905_1511_1_435 e) (ec99905_1511_1_607 e)

private theorem ec99905_1511_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_57 (ec99905_1511_1_380 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_57 ec99905_1511_1_193 (ec99905_1511_1_380 e) (ec99905_1511_1_608 e)

private theorem ec99905_1511_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_247 (ec99905_1511_1_563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_247 (ec99905_1511_1_64 e) (ec99905_1511_1_563 e) (ec99905_1511_1_568 e)

private theorem ec99905_1511_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_28 (ec99905_1511_1_189 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_28 (ec99905_1511_1_243 e) (ec99905_1511_1_189 e) (ec99905_1511_1_609 e)

private theorem ec99905_1511_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_1511_1_212 e) (ec99905_1511_1_368 e) (ec99905_1511_1_383 e) (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_259 e (ec99905_1511_1_368 e)) (ec99905_1511_1_426 e) (ec99905_1511_1_459 e) (ec99905_1511_1_224 e (ec99905_1511_1_368 e) (ec99905_1511_1_292 e) (ec99905_1511_1_399 e) (ec99905_1511_1_459 e) (ec99905_1511_1_218 e) (ec99905_1511_1_376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_1511_1_368 e) (ec99905_1511_1_292 e) ec99905_1511_1_40 (ec99905_1511_1_292 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_1511_1_292 e)))) (ec99905_1511_1_375 e (ec99905_1511_1_212 e) (ec99905_1511_1_399 e) (ec99905_1511_1_292 e) (ec99905_1511_1_459 e) (ec99905_1511_1_376 e) (ec99905_1511_1_218 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_368 e) ec99905_1511_1_40 (ec99905_1511_1_292 e) (ec99905_1511_1_292 e) (ec99905_1511_1_301 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_438 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_1511_1_293 e) (ec99905_1511_1_38 e))

private theorem ec99905_1511_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_425 e) (ec99905_1511_1_426 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_1511_1_368 e) (ec99905_1511_1_204 e) (ec99905_1511_1_212 e) (ec99905_1511_1_425 e) (ec99905_1511_1_426 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_389 e (ec99905_1511_1_204 e)) (ec99905_1511_1_425 e) (ec99905_1511_1_460 e) (ec99905_1511_1_375 e (ec99905_1511_1_204 e) (ec99905_1511_1_399 e) (ec99905_1511_1_290 e) (ec99905_1511_1_460 e) (ec99905_1511_1_376 e) (ec99905_1511_1_219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_1511_1_204 e) (ec99905_1511_1_399 e) ec99905_1511_1_40 (ec99905_1511_1_399 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_1511_1_399 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_204 e) (ec99905_1511_1_368 e) (ec99905_1511_1_290 e) (ec99905_1511_1_399 e) (ec99905_1511_1_460 e) (ec99905_1511_1_219 e) (ec99905_1511_1_376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_204 e) ec99905_1511_1_40 (ec99905_1511_1_399 e) (ec99905_1511_1_399 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_1511_1_399 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_426 e)) (ec99905_1511_1_96 e)

private theorem ec99905_1511_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_1 (ec99905_1511_1_98 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_1 ec99905_1511_1_40 (ec99905_1511_1_98 e) (ec99905_1511_1_611 e)

private theorem ec99905_1511_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)) ec99905_1511_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_145 ec99905_1511_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_521 e ec99905_1511_1_1 ec99905_1511_1_40 (ec99905_1511_1_98 e) (ec99905_1511_1_611 e)

private theorem ec99905_1511_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_237 (ec99905_1511_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_237 (ec99905_1511_1_444 e) (ec99905_1511_1_589 e) (ec99905_1511_1_595 e)

private theorem ec99905_1511_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_236 (ec99905_1511_1_560 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_236 (ec99905_1511_1_174 e) (ec99905_1511_1_560 e) (ec99905_1511_1_610 e)

private theorem ec99905_1511_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_1511_1_302 e) (ec99905_1511_1_310 e) (ec99905_1511_1_309 e) (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_339 e (ec99905_1511_1_310 e)) (ec99905_1511_1_438 e) (ec99905_1511_1_467 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_302 e) (ec99905_1511_1_310 e) (ec99905_1511_1_364 e) (ec99905_1511_1_378 e) (ec99905_1511_1_467 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_72 e) (ec99905_1511_1_212 e) (ec99905_1511_1_186 e) (ec99905_1511_1_292 e) (ec99905_1511_1_364 e) (ec99905_1511_1_94 e) (ec99905_1511_1_218 e) (ec99905_1511_1_92 e ec99905_1511_1_40 (ec99905_1511_1_292 e) (ec99905_1511_1_292 e) (ec99905_1511_1_301 e))) (ec99905_1511_1_315 e) (ec99905_1511_1_92 e (ec99905_1511_1_292 e) (ec99905_1511_1_378 e) (ec99905_1511_1_430 e) (ec99905_1511_1_532 e))) (ec99905_1511_1_224 e (ec99905_1511_1_383 e) (ec99905_1511_1_292 e) (ec99905_1511_1_404 e) (ec99905_1511_1_467 e) (ec99905_1511_1_218 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_310 e) (ec99905_1511_1_72 e) (ec99905_1511_1_378 e) (ec99905_1511_1_186 e) (ec99905_1511_1_404 e) (ec99905_1511_1_315 e) (ec99905_1511_1_94 e) (ec99905_1511_1_90 e (ec99905_1511_1_378 e) ec99905_1511_1_40 (ec99905_1511_1_378 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_1511_1_378 e)))) (ec99905_1511_1_90 e (ec99905_1511_1_292 e) (ec99905_1511_1_378 e) (ec99905_1511_1_430 e) (ec99905_1511_1_532 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_437 e)) (ec99905_1511_1_242 e)

private theorem ec99905_1511_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_203) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_203 (ec99905_1511_1_156 e) (ec99905_1511_1_581 e) (ec99905_1511_1_616 e)

private theorem ec99905_1511_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_203 (ec99905_1511_1_581 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_203 (ec99905_1511_1_156 e) (ec99905_1511_1_581 e) (ec99905_1511_1_616 e)

private theorem ec99905_1511_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_211 (ec99905_1511_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_211 (ec99905_1511_1_65 e) (ec99905_1511_1_557 e) (ec99905_1511_1_617 e)

private theorem ec99905_1511_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_196 (ec99905_1511_1_553 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_196 (ec99905_1511_1_233 e) (ec99905_1511_1_553 e) (ec99905_1511_1_621 e)

private theorem ec99905_1511_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_191 (ec99905_1511_1_565 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_191 (ec99905_1511_1_181 e) (ec99905_1511_1_565 e) (ec99905_1511_1_620 e)

private theorem ec99905_1511_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_175 (ec99905_1511_1_544 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_175 (ec99905_1511_1_244 e) (ec99905_1511_1_544 e) (ec99905_1511_1_622 e)

private theorem ec99905_1511_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_178 (ec99905_1511_1_564 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_178 (ec99905_1511_1_44 e) (ec99905_1511_1_564 e) (ec99905_1511_1_623 e)

private theorem ec99905_1511_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_166 (ec99905_1511_1_534 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_166 (ec99905_1511_1_320 e) (ec99905_1511_1_534 e) (ec99905_1511_1_624 e)

private theorem ec99905_1511_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (ec99905_1511_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 ec99905_1511_1_152) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_569 e ec99905_1511_1_152 (ec99905_1511_1_210 e) (ec99905_1511_1_513 e) (ec99905_1511_1_626 e)

private theorem ec99905_1511_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_152 (ec99905_1511_1_513 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_152 (ec99905_1511_1_210 e) (ec99905_1511_1_513 e) (ec99905_1511_1_626 e)

private theorem ec99905_1511_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_167) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_167 (ec99905_1511_1_308 e) (ec99905_1511_1_559 e) (ec99905_1511_1_625 e)

private theorem ec99905_1511_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_167 (ec99905_1511_1_559 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_167 (ec99905_1511_1_308 e) (ec99905_1511_1_559 e) (ec99905_1511_1_625 e)

private theorem ec99905_1511_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_132 (ec99905_1511_1_502 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_132 (ec99905_1511_1_243 e) (ec99905_1511_1_502 e) (ec99905_1511_1_628 e)

private theorem ec99905_1511_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_112 (ec99905_1511_1_478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_112 (ec99905_1511_1_100 e) (ec99905_1511_1_478 e) (ec99905_1511_1_631 e)

private theorem ec99905_1511_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_143 (ec99905_1511_1_554 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_143 (ec99905_1511_1_319 e) (ec99905_1511_1_554 e) (ec99905_1511_1_630 e)

private theorem ec99905_1511_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (ec99905_1511_1_107 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 ec99905_1511_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_569 e ec99905_1511_1_80 (ec99905_1511_1_107 e) (ec99905_1511_1_431 e) (ec99905_1511_1_632 e)

private theorem ec99905_1511_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_80 (ec99905_1511_1_431 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_80 (ec99905_1511_1_107 e) (ec99905_1511_1_431 e) (ec99905_1511_1_632 e)

private theorem ec99905_1511_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_138 (ec99905_1511_1_551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_138 (ec99905_1511_1_106 e) (ec99905_1511_1_551 e) (ec99905_1511_1_633 e)

private theorem ec99905_1511_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_51 (ec99905_1511_1_353 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_51 (ec99905_1511_1_234 e) (ec99905_1511_1_353 e) (ec99905_1511_1_635 e)

private theorem ec99905_1511_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_37 (ec99905_1511_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_37 ec99905_1511_1_193 (ec99905_1511_1_199 e) (ec99905_1511_1_637 e)

private theorem ec99905_1511_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_213 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_119 (ec99905_1511_1_213 e) (ec99905_1511_1_545 e) (ec99905_1511_1_636 e)

private theorem ec99905_1511_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_119 (ec99905_1511_1_545 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_119 (ec99905_1511_1_213 e) (ec99905_1511_1_545 e) (ec99905_1511_1_636 e)

private theorem ec99905_1511_1_641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_119 (ec99905_1511_1_213 e) (ec99905_1511_1_545 e) (ec99905_1511_1_636 e)

private theorem ec99905_1511_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_475) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_475 Bool.false (nat_lit 32767999) (ec99905_1511_1_574 e (ec99905_1511_1_243 e) (ec99905_1511_1_64 e) ec99905_1511_1_329 ec99905_1511_1_388 (ec99905_1511_1_570 e ec99905_1511_1_132 (ec99905_1511_1_243 e) (ec99905_1511_1_502 e) (ec99905_1511_1_628 e)) (ec99905_1511_1_569 e ec99905_1511_1_247 (ec99905_1511_1_64 e) (ec99905_1511_1_563 e) (ec99905_1511_1_568 e)) (ec99905_1511_1_391 e ec_h0))

private theorem ec99905_1511_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_35 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_257 ec99905_1511_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_570 e ec99905_1511_1_5 (ec99905_1511_1_35 e) ec99905_1511_1_108 (ec99905_1511_1_638 e)

private theorem ec99905_1511_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (ec99905_1511_1_35 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 ec99905_1511_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_569 e ec99905_1511_1_5 (ec99905_1511_1_35 e) ec99905_1511_1_108 (ec99905_1511_1_638 e)

private theorem ec99905_1511_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_5 ec99905_1511_1_108 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_5 (ec99905_1511_1_35 e) ec99905_1511_1_108 (ec99905_1511_1_638 e)

private theorem ec99905_1511_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_452 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_484 ec99905_1511_1_452) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_484 ec99905_1511_1_452 Bool.false Bool.false (ec99905_1511_1_578 e ec99905_1511_1_481 Bool.false (nat_lit 65535) (ec99905_1511_1_572 e (ec99905_1511_1_105 e) (ec99905_1511_1_233 e) ec99905_1511_1_384 ec99905_1511_1_362 (ec99905_1511_1_579 e (ec99905_1511_1_65 e) ec99905_1511_1_371 (nat_lit 1000) (ec99905_1511_1_570 e ec99905_1511_1_211 (ec99905_1511_1_65 e) (ec99905_1511_1_557 e) (ec99905_1511_1_617 e))) (ec99905_1511_1_569 e ec99905_1511_1_196 (ec99905_1511_1_233 e) (ec99905_1511_1_553 e) (ec99905_1511_1_621 e)) (ec99905_1511_1_169 e)))

private theorem ec99905_1511_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_1511_1_193) (Nat.mul (nat_lit 2) ec99905_1511_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_576 e ec99905_1511_1_193 ec99905_1511_1_285 (nat_lit 2) (ec99905_1511_1_569 e ec99905_1511_1_37 ec99905_1511_1_193 (ec99905_1511_1_199 e) (ec99905_1511_1_637 e))

private theorem ec99905_1511_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1511_1_193)) (Nat.mul (nat_lit 100) ec99905_1511_1_287) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_579 e ec99905_1511_1_193 ec99905_1511_1_287 (nat_lit 100) (ec99905_1511_1_570 e ec99905_1511_1_37 ec99905_1511_1_193 (ec99905_1511_1_199 e) (ec99905_1511_1_637 e))

private theorem ec99905_1511_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_403 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_479 ec99905_1511_1_403) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_479 ec99905_1511_1_403 Bool.false Bool.false (ec99905_1511_1_599 e ec99905_1511_1_476 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_1511_1_594 e) (ec99905_1511_1_156 e) (ec99905_1511_1_181 e) ec99905_1511_1_366 ec99905_1511_1_358 (ec99905_1511_1_597 e ec99905_1511_1_203 (ec99905_1511_1_156 e) (ec99905_1511_1_581 e) (ec99905_1511_1_616 e)) (ec99905_1511_1_596 e ec99905_1511_1_191 (ec99905_1511_1_181 e) (ec99905_1511_1_565 e) (ec99905_1511_1_620 e)) (ec99905_1511_1_168 e).2))

private theorem ec99905_1511_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add ec99905_1511_1_351 ec99905_1511_1_411) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_525 e ec99905_1511_1_351 ec99905_1511_1_411 Bool.true Bool.true (ec99905_1511_1_528 e ec99905_1511_1_206 ec99905_1511_1_59 ec99905_1511_1_232 ec99905_1511_1_187 (ec99905_1511_1_531 e ec99905_1511_1_193 ec99905_1511_1_215 (nat_lit 100) (ec99905_1511_1_520 e ec99905_1511_1_57 ec99905_1511_1_193 (ec99905_1511_1_380 e) (ec99905_1511_1_608 e))) (ec99905_1511_1_527 e ec99905_1511_1_40 ec99905_1511_1_176 (nat_lit 70) (ec99905_1511_1_615 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2) (ec99905_1511_1_525 e ec99905_1511_1_225 ec99905_1511_1_359 Bool.true Bool.false (ec99905_1511_1_529 e ec99905_1511_1_188 Bool.true (nat_lit 1844674407370955161529) (ec99905_1511_1_528 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 (nat_lit 0) ec99905_1511_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_1511_1_523 e)) (ec99905_1511_1_615 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_1511_1_529 e ec99905_1511_1_349 Bool.false (nat_lit 99) (ec99905_1511_1_530 e (ec99905_1511_1_210 e) (ec99905_1511_1_243 e) ec99905_1511_1_230 ec99905_1511_1_194 (ec99905_1511_1_520 e ec99905_1511_1_93 (ec99905_1511_1_210 e) (ec99905_1511_1_435 e) (ec99905_1511_1_607 e)) (ec99905_1511_1_521 e ec99905_1511_1_28 (ec99905_1511_1_243 e) (ec99905_1511_1_189 e) (ec99905_1511_1_609 e)) (ec99905_1511_1_228 e))))

private theorem ec99905_1511_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_1511_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_257 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_570 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851565442282056540487680)) (ec99905_1511_1_645 e)

private theorem ec99905_1511_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) ec99905_1511_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_569 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851565442282056540487680)) (ec99905_1511_1_645 e)

private theorem ec99905_1511_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) ec99905_1511_1_59 ec99905_1511_1_279 → @LT.lt Real Real.instLT ec99905_1511_1_206 ec99905_1511_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_298 ec99905_1511_1_279) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_580 e ec99905_1511_1_206 ec99905_1511_1_59 ec99905_1511_1_298 ec99905_1511_1_279 (ec99905_1511_1_648 e)

private theorem ec99905_1511_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_308 e) ec99905_1511_1_340 → @LE.le Real Real.instLE (ec99905_1511_1_213 e) (ec99905_1511_1_308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_303 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_602 e (ec99905_1511_1_213 e) (ec99905_1511_1_308 e) ec99905_1511_1_303 ec99905_1511_1_340 (ec99905_1511_1_639 e)

private theorem ec99905_1511_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_539 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_477 ec99905_1511_1_539) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_477 ec99905_1511_1_539 Bool.false Bool.false (ec99905_1511_1_642 e ec_h0)

private theorem ec99905_1511_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_82 (ec99905_1511_1_537 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_82 (ec99905_1511_1_240 e) (ec99905_1511_1_537 e) (ec99905_1511_1_640 e)

private theorem ec99905_1511_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_240 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_82 (ec99905_1511_1_240 e) (ec99905_1511_1_537 e) (ec99905_1511_1_640 e)

private theorem ec99905_1511_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_240 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_82 (ec99905_1511_1_240 e) (ec99905_1511_1_537 e) (ec99905_1511_1_640 e)

private theorem ec99905_1511_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_1511_1_270 (ec99905_1511_1_233 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) (Nat.add ec99905_1511_1_372 ec99905_1511_1_365) ec99905_1511_1_270 (ec99905_1511_1_233 e) (Nat.add ec99905_1511_1_133 ec99905_1511_1_162) (ec99905_1511_1_101 ec99905_1511_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_1511_1_464 e) ec99905_1511_1_58 ec99905_1511_1_207 ec99905_1511_1_133 ec99905_1511_1_162 (ec99905_1511_1_465 e ec99905_1511_1_16 ec99905_1511_1_58 ec99905_1511_1_123 (ec99905_1511_1_561 e)) (ec99905_1511_1_468 e ec99905_1511_1_193 ec99905_1511_1_150 (nat_lit 64) (ec99905_1511_1_465 e ec99905_1511_1_31 ec99905_1511_1_193 ec99905_1511_1_223 (ec99905_1511_1_546 e)))) (ec99905_1511_1_463 e ec99905_1511_1_47 (ec99905_1511_1_233 e) ec99905_1511_1_370 (ec99905_1511_1_466 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_1511_1_471 e ec99905_1511_1_372 ec99905_1511_1_365 Bool.true Bool.true (ec99905_1511_1_471 e ec99905_1511_1_173 ec99905_1511_1_282 Bool.false Bool.true (ec99905_1511_1_469 e ec99905_1511_1_151 Bool.false (nat_lit 9) (ec99905_1511_1_470 e ec99905_1511_1_58 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_136 (nat_lit 0) (ec99905_1511_1_463 e ec99905_1511_1_16 ec99905_1511_1_58 ec99905_1511_1_123 (ec99905_1511_1_561 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_1511_1_464 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_1511_1_58 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_1511_1_469 e ec99905_1511_1_268 Bool.true (nat_lit 63) (ec99905_1511_1_473 e ec99905_1511_1_209 ec99905_1511_1_67 ec99905_1511_1_159 ec99905_1511_1_128 (ec99905_1511_1_472 e ec99905_1511_1_193 ec99905_1511_1_149 (nat_lit 10) (ec99905_1511_1_463 e ec99905_1511_1_31 ec99905_1511_1_193 ec99905_1511_1_223 (ec99905_1511_1_546 e))) (ec99905_1511_1_468 e ec99905_1511_1_40 ec99905_1511_1_122 (nat_lit 7) (ec99905_1511_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 (Nat.add ec99905_1511_1_124 ec99905_1511_1_86) ec99905_1511_1_209 ec99905_1511_1_67 (Nat.mul (nat_lit 10) ec99905_1511_1_95) (Nat.mul (nat_lit 7) ec99905_1511_1_49) (ec99905_1511_1_338 ec99905_1511_1_193 ec99905_1511_1_95 (nat_lit 10) (ec99905_1511_1_332 ec99905_1511_1_15 ec99905_1511_1_193 ec99905_1511_1_116 ec99905_1511_1_334)) (ec99905_1511_1_341 ec99905_1511_1_40 ec99905_1511_1_49 (nat_lit 7) (ec99905_1511_1_333 (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_1511_1_498)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_1511_1_331 ec99905_1511_1_206 ec99905_1511_1_59 ec99905_1511_1_124 ec99905_1511_1_86 (ec99905_1511_1_341 ec99905_1511_1_193 ec99905_1511_1_88 (nat_lit 100) (ec99905_1511_1_333 ec99905_1511_1_15 ec99905_1511_1_193 ec99905_1511_1_116 ec99905_1511_1_334)) (ec99905_1511_1_338 ec99905_1511_1_40 ec99905_1511_1_53 (nat_lit 70) (ec99905_1511_1_332 (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_1511_1_498)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_1511_1_471 e ec99905_1511_1_283 ec99905_1511_1_157 Bool.false Bool.true (ec99905_1511_1_469 e ec99905_1511_1_265 Bool.false (nat_lit 9) (ec99905_1511_1_470 e ec99905_1511_1_66 (ec99905_1511_1_233 e) ec99905_1511_1_139 ec99905_1511_1_163 (ec99905_1511_1_472 e ec99905_1511_1_40 ec99905_1511_1_113 (nat_lit 100000) (ec99905_1511_1_463 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_1511_1_585 e))) (ec99905_1511_1_465 e ec99905_1511_1_47 (ec99905_1511_1_233 e) ec99905_1511_1_370 (ec99905_1511_1_466 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) (Nat.add ec99905_1511_1_251 ec99905_1511_1_248) ec99905_1511_1_66 (ec99905_1511_1_233 e) (Nat.mul (nat_lit 100000) ec99905_1511_1_83) (ec99905_1511_1_62 ec99905_1511_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_1511_1_396 e) ec99905_1511_1_40 ec99905_1511_1_83 (nat_lit 100000) (ec99905_1511_1_397 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_1511_1_547 e))) (ec99905_1511_1_393 e ec99905_1511_1_0 (ec99905_1511_1_233 e) ec99905_1511_1_120 (ec99905_1511_1_518 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1511_1_396 e) ec99905_1511_1_251 ec99905_1511_1_248 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1511_1_396 e) ec99905_1511_1_238 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1511_1_396 e) ec99905_1511_1_63 (ec99905_1511_1_65 e) ec99905_1511_1_111 ec99905_1511_1_135 (ec99905_1511_1_400 e ec99905_1511_1_40 ec99905_1511_1_77 (nat_lit 100) (ec99905_1511_1_393 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_1511_1_547 e))) (ec99905_1511_1_397 e ec99905_1511_1_29 (ec99905_1511_1_65 e) (ec99905_1511_1_312 e) (ec99905_1511_1_398 e)) (ec99905_1511_1_79 ec99905_1511_1_200 (ec99905_1511_1_65 e) (ec99905_1511_1_79 ec99905_1511_1_179 ec99905_1511_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_1511_1_179 ec99905_1511_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_1511_1_179 ec99905_1511_1_40 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_1511_1_200 ec99905_1511_1_179 ec99905_1511_1_183.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_1511_1_182 (ec99905_1511_1_41 e) (ec99905_1511_1_18 e ec_h0) ec99905_1511_1_185)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_1511_1_396 e) (ec99905_1511_1_105 e) (ec99905_1511_1_233 e) ec99905_1511_1_144 ec99905_1511_1_114 (ec99905_1511_1_400 e (ec99905_1511_1_65 e) ec99905_1511_1_129 (nat_lit 1000) (ec99905_1511_1_393 e ec99905_1511_1_29 (ec99905_1511_1_65 e) (ec99905_1511_1_312 e) (ec99905_1511_1_398 e))) (ec99905_1511_1_397 e ec99905_1511_1_0 (ec99905_1511_1_233 e) ec99905_1511_1_120 (ec99905_1511_1_518 e)) (ec99905_1511_1_169 e)))))) (ec99905_1511_1_469 e ec99905_1511_1_134 Bool.true (nat_lit 999551) (ec99905_1511_1_473 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 (nat_lit 0) ec99905_1511_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_1511_1_464 e)) (ec99905_1511_1_591 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_1511_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) ec99905_1511_1_540 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add ec99905_1511_1_499 ec99905_1511_1_540) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_525 e ec99905_1511_1_499 ec99905_1511_1_540 Bool.true Bool.true (ec99905_1511_1_650 e)

private theorem ec99905_1511_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_1511_1_40) (Nat.mul (nat_lit 70) ec99905_1511_1_264) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_588 e (nat_lit 70) (ec99905_1511_1_652 e)

private theorem ec99905_1511_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_1511_1_40)) (Nat.mul (nat_lit 18446744073709551616) ec99905_1511_1_269) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_579 e ec99905_1511_1_40 ec99905_1511_1_269 (nat_lit 18446744073709551616) (ec99905_1511_1_651 e)

private theorem ec99905_1511_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_1511_1_40) (Nat.mul (nat_lit 1048576) ec99905_1511_1_264) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_588 e (nat_lit 1048576) (ec99905_1511_1_652 e)

private theorem ec99905_1511_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_210 e) ec99905_1511_1_73 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_210 e) ec99905_1511_1_73) (ec99905_1511_1_233 e) ec99905_1511_1_270 (ec99905_1511_1_26 (nat_lit 64) (ec99905_1511_1_210 e) ec99905_1511_1_40 ((ec99905_1511_1_158 e).1 (ec99905_1511_1_369 e ec_h0))) (ec99905_1511_1_659 e ec_h0)

private theorem ec99905_1511_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_1511_1_73 (ec99905_1511_1_210 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_1511_1_210 e) ec99905_1511_1_73 (ec99905_1511_1_664 e ec_h0)

private theorem ec99905_1511_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add (nat_lit 0) ec99905_1511_1_264) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_580 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 (nat_lit 0) ec99905_1511_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_1511_1_571 e)) (ec99905_1511_1_652 e)

private theorem ec99905_1511_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add (nat_lit 0) ec99905_1511_1_264) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_666 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_1511_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_213 e) ec99905_1511_1_304 → @Eq Real (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_294 ec99905_1511_1_304) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) ec99905_1511_1_294 ec99905_1511_1_304 (ec99905_1511_1_658 e)

private theorem ec99905_1511_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (ec99905_1511_1_210 e) ec99905_1511_1_342 → @LT.lt Real Real.instLT ec99905_1511_1_73 (ec99905_1511_1_210 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_272 ec99905_1511_1_342) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_580 e ec99905_1511_1_73 (ec99905_1511_1_210 e) ec99905_1511_1_272 ec99905_1511_1_342 (ec99905_1511_1_662 e)

private theorem ec99905_1511_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_1511_1_318 e) (ec99905_1511_1_156 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_346 ec99905_1511_1_367) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_600 e (ec99905_1511_1_318 e) (ec99905_1511_1_156 e) ec99905_1511_1_346 ec99905_1511_1_367 (ec99905_1511_1_604 e (ec99905_1511_1_308 e) ec99905_1511_1_336 (nat_lit 4) (ec99905_1511_1_597 e ec99905_1511_1_167 (ec99905_1511_1_308 e) (ec99905_1511_1_559 e) (ec99905_1511_1_625 e))) (ec99905_1511_1_619 e)

private theorem ec99905_1511_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_8 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_52 (ec99905_1511_1_8 e) (ec99905_1511_1_535 e) (ec99905_1511_1_656 e)

private theorem ec99905_1511_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_52 (ec99905_1511_1_535 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_52 (ec99905_1511_1_8 e) (ec99905_1511_1_535 e) (ec99905_1511_1_656 e)

private theorem ec99905_1511_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_8 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_52 (ec99905_1511_1_8 e) (ec99905_1511_1_535 e) (ec99905_1511_1_656 e)

private theorem ec99905_1511_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_64 e) (ec99905_1511_1_35 e))) (Nat.add ec99905_1511_1_387 ec99905_1511_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_1511_1_571 e) (ec99905_1511_1_64 e) (ec99905_1511_1_35 e) ec99905_1511_1_387 ec99905_1511_1_273 (ec99905_1511_1_570 e ec99905_1511_1_247 (ec99905_1511_1_64 e) (ec99905_1511_1_563 e) (ec99905_1511_1_568 e)) (ec99905_1511_1_643 e)

private theorem ec99905_1511_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 604462891360570513596612607)) ec99905_1511_1_276) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_578 e ec99905_1511_1_276 Bool.true (nat_lit 604462891360570513596612607) (ec99905_1511_1_667 e)

private theorem ec99905_1511_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_1511_1_107 e) (ec99905_1511_1_65 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_306 ec99905_1511_1_374) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_574 e (ec99905_1511_1_107 e) (ec99905_1511_1_65 e) ec99905_1511_1_306 ec99905_1511_1_374 (ec99905_1511_1_570 e ec99905_1511_1_80 (ec99905_1511_1_107 e) (ec99905_1511_1_431 e) (ec99905_1511_1_632 e)) (ec99905_1511_1_569 e ec99905_1511_1_211 (ec99905_1511_1_65 e) (ec99905_1511_1_557 e) (ec99905_1511_1_617 e))

private theorem ec99905_1511_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_306 ec99905_1511_1_374) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_676 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_1511_1_68 e) (ec99905_1511_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_1511_1_32 e) (ec99905_1511_1_4 e) (ec99905_1511_1_23 e ec_h0).2) (ec99905_1511_1_402 e ec_h0))

private theorem ec99905_1511_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e))) (Nat.mul (nat_lit 2) ec99905_1511_1_288) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_604 e (ec99905_1511_1_8 e) ec99905_1511_1_288 (nat_lit 2) (ec99905_1511_1_671 e)

private theorem ec99905_1511_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_434 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_24 (ec99905_1511_1_434 e) (ec99905_1511_1_504 e) (ec99905_1511_1_672 e)

private theorem ec99905_1511_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_434 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_24 (ec99905_1511_1_434 e) (ec99905_1511_1_504 e) (ec99905_1511_1_672 e)

private theorem ec99905_1511_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_24 (ec99905_1511_1_504 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_24 (ec99905_1511_1_434 e) (ec99905_1511_1_504 e) (ec99905_1511_1_672 e)

private theorem ec99905_1511_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_409 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_289 ec99905_1511_1_409) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_289 ec99905_1511_1_409 Bool.true Bool.true (ec99905_1511_1_675 e)

private theorem ec99905_1511_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (ec99905_1511_1_174 e) ec99905_1511_1_382 → @Eq Real (ec99905_1511_1_174 e) (ec99905_1511_1_140 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_454 ec99905_1511_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_572 e (ec99905_1511_1_140 e) (ec99905_1511_1_174 e) ec99905_1511_1_454 ec99905_1511_1_382 (ec99905_1511_1_674 e)

private theorem ec99905_1511_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_1511_1_458) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_458 Bool.false (nat_lit 65535999) (ec99905_1511_1_677 e ec_h0)

private theorem ec99905_1511_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_423 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_2 (ec99905_1511_1_423 e) (ec99905_1511_1_337 e) (ec99905_1511_1_681 e)

private theorem ec99905_1511_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_2 (ec99905_1511_1_337 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_2 (ec99905_1511_1_423 e) (ec99905_1511_1_337 e) (ec99905_1511_1_681 e)

private theorem ec99905_1511_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_2 (ec99905_1511_1_423 e) (ec99905_1511_1_337 e) (ec99905_1511_1_681 e)

private theorem ec99905_1511_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_444 e) ec99905_1511_1_379 → @Eq Real (ec99905_1511_1_434 e) (ec99905_1511_1_444 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_275 ec99905_1511_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_434 e) (ec99905_1511_1_444 e) ec99905_1511_1_275 ec99905_1511_1_379 (ec99905_1511_1_679 e)

private theorem ec99905_1511_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_511 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_461 ec99905_1511_1_511) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_461 ec99905_1511_1_511 Bool.false Bool.false (ec99905_1511_1_684 e ec_h0)

private theorem ec99905_1511_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_107 e) (ec99905_1511_1_244 e)) (Nat.add ec99905_1511_1_305 ec99905_1511_1_354) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_582 e (ec99905_1511_1_244 e) ec99905_1511_1_305 ec99905_1511_1_354 (ec99905_1511_1_634 e) (ec99905_1511_1_569 e ec99905_1511_1_175 (ec99905_1511_1_244 e) (ec99905_1511_1_544 e) (ec99905_1511_1_622 e))

private theorem ec99905_1511_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_311 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e (nat_lit 1) (ec99905_1511_1_311 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 112)) (ec99905_1511_1_686 e)

private theorem ec99905_1511_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_311 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e (nat_lit 1) (ec99905_1511_1_311 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 112)) (ec99905_1511_1_686 e)

private theorem ec99905_1511_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_243 e) (ec99905_1511_1_210 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_335 ec99905_1511_1_322) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_572 e (ec99905_1511_1_210 e) (ec99905_1511_1_243 e) ec99905_1511_1_335 ec99905_1511_1_322 (ec99905_1511_1_570 e ec99905_1511_1_152 (ec99905_1511_1_210 e) (ec99905_1511_1_513 e) (ec99905_1511_1_626 e)) (ec99905_1511_1_569 e ec99905_1511_1_132 (ec99905_1511_1_243 e) (ec99905_1511_1_502 e) (ec99905_1511_1_628 e))

private theorem ec99905_1511_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_335 ec99905_1511_1_322) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_693 e (ec99905_1511_1_228 e)

private theorem ec99905_1511_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_434 e) ec99905_1511_1_278 → @Eq Real (ec99905_1511_1_423 e) (ec99905_1511_1_434 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_266 ec99905_1511_1_278) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_423 e) (ec99905_1511_1_434 e) ec99905_1511_1_266 ec99905_1511_1_278 (ec99905_1511_1_685 e)

private theorem ec99905_1511_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_244 e) (ec99905_1511_1_234 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_356 ec99905_1511_1_295) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_577 e (ec99905_1511_1_244 e) (ec99905_1511_1_234 e) ec99905_1511_1_356 ec99905_1511_1_295 (ec99905_1511_1_570 e ec99905_1511_1_175 (ec99905_1511_1_244 e) (ec99905_1511_1_544 e) (ec99905_1511_1_622 e)) (ec99905_1511_1_569 e ec99905_1511_1_51 (ec99905_1511_1_234 e) (ec99905_1511_1_353 e) (ec99905_1511_1_635 e))

private theorem ec99905_1511_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add ec99905_1511_1_197 ec99905_1511_1_229) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_528 e ec99905_1511_1_73 (ec99905_1511_1_210 e) ec99905_1511_1_197 ec99905_1511_1_229 (ec99905_1511_1_531 e ec99905_1511_1_40 ec99905_1511_1_177 (nat_lit 18446744073709551616) (ec99905_1511_1_520 e ec99905_1511_1_1 ec99905_1511_1_40 (ec99905_1511_1_98 e) (ec99905_1511_1_611 e))) (ec99905_1511_1_521 e ec99905_1511_1_93 (ec99905_1511_1_210 e) (ec99905_1511_1_435 e) (ec99905_1511_1_607 e)) (ec99905_1511_1_665 e ec_h0)

private theorem ec99905_1511_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_449) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_578 e ec99905_1511_1_449 Bool.false (nat_lit 32767999) (ec99905_1511_1_694 e)

private theorem ec99905_1511_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_356 ec99905_1511_1_295) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_696 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_1511_1_239 e) (ec99905_1511_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec99905_1511_1_239 e) (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_240 e) (ec99905_1511_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_239 e) (ec99905_1511_1_240 e) (ec99905_1511_1_386 e))) (ec99905_1511_1_141 e)))

private theorem ec99905_1511_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_1511_1_347) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_529 e ec99905_1511_1_347 Bool.true (nat_lit 99) (ec99905_1511_1_697 e ec_h0)

private theorem ec99905_1511_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_319 e) ec99905_1511_1_323 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_311 e) (ec99905_1511_1_319 e)) (Nat.add ec99905_1511_1_255 ec99905_1511_1_323) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_601 e (ec99905_1511_1_311 e) (ec99905_1511_1_319 e) ec99905_1511_1_255 ec99905_1511_1_323 (ec99905_1511_1_691 e)

private theorem ec99905_1511_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) ec99905_1511_1_417 → @Eq Real (ec99905_1511_1_311 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_256 ec99905_1511_1_417) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_311 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) ec99905_1511_1_256 ec99905_1511_1_417 (ec99905_1511_1_692 e)

private theorem ec99905_1511_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_174 e) (ec99905_1511_1_140 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_454 ec99905_1511_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_683 e (ec99905_1511_1_569 e ec99905_1511_1_236 (ec99905_1511_1_174 e) (ec99905_1511_1_560 e) (ec99905_1511_1_610 e))

private theorem ec99905_1511_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) ec99905_1511_1_410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add ec99905_1511_1_360 ec99905_1511_1_410) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_525 e ec99905_1511_1_360 ec99905_1511_1_410 Bool.true Bool.false (ec99905_1511_1_700 e ec_h0)

private theorem ec99905_1511_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_454 ec99905_1511_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_703 e (ec99905_1511_1_480 e ec_h0)

private theorem ec99905_1511_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_1511_1_106 e) (ec99905_1511_1_44 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_317 ec99905_1511_1_348) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_602 e (ec99905_1511_1_106 e) (ec99905_1511_1_44 e) ec99905_1511_1_317 ec99905_1511_1_348 (ec99905_1511_1_597 e ec99905_1511_1_138 (ec99905_1511_1_106 e) (ec99905_1511_1_551 e) (ec99905_1511_1_633 e)) (ec99905_1511_1_596 e ec99905_1511_1_178 (ec99905_1511_1_44 e) (ec99905_1511_1_564 e) (ec99905_1511_1_623 e))

private theorem ec99905_1511_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_317 ec99905_1511_1_348) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_706 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_1511_1_72 e) (ec99905_1511_1_19 e) (OAI.NumberTheory.Transcendence.Mobile.Layout.cardJ e) (ec99905_1511_1_103 (ec99905_1511_1_72 e) ec99905_1511_1_274 (ec99905_1511_1_39 (ec99905_1511_1_38 e) (@Fintype.card_pos (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) (OAI.NumberTheory.Transcendence.Mobile.Layout.nonemptyJ e))).1))

private theorem ec99905_1511_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_443) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_578 e ec99905_1511_1_443 Bool.false (nat_lit 32767999) (ec99905_1511_1_699 e)

private theorem ec99905_1511_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_319 e) (ec99905_1511_1_308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_326 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_319 e) (ec99905_1511_1_308 e) ec99905_1511_1_326 ec99905_1511_1_340 (ec99905_1511_1_597 e ec99905_1511_1_143 (ec99905_1511_1_319 e) (ec99905_1511_1_554 e) (ec99905_1511_1_630 e)) (ec99905_1511_1_629 e)

private theorem ec99905_1511_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_326 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_709 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_1511_1_204 e) (ec99905_1511_1_32 e)).2.2.1

private theorem ec99905_1511_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_434 e) (ec99905_1511_1_444 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_275 ec99905_1511_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_688 e (ec99905_1511_1_596 e ec99905_1511_1_237 (ec99905_1511_1_444 e) (ec99905_1511_1_589 e) (ec99905_1511_1_595 e))

private theorem ec99905_1511_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_533 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_456 ec99905_1511_1_533) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_456 ec99905_1511_1_533 Bool.false Bool.false (ec99905_1511_1_698 e)

private theorem ec99905_1511_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_509) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_509 Bool.false (nat_lit 32767999) (ec99905_1511_1_705 e ec_h0)

private theorem ec99905_1511_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_448) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_448 Bool.false (nat_lit 1) (ec99905_1511_1_707 e)

private theorem ec99905_1511_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_447) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_447 Bool.false (nat_lit 1) (ec99905_1511_1_710 e)

private theorem ec99905_1511_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_320 e) ec99905_1511_1_216) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_573 e (ec99905_1511_1_320 e) ec99905_1511_1_216 ec99905_1511_1_344 ec99905_1511_1_296 (ec99905_1511_1_569 e ec99905_1511_1_166 (ec99905_1511_1_320 e) (ec99905_1511_1_534 e) (ec99905_1511_1_624 e)) (ec99905_1511_1_647 e)

private theorem ec99905_1511_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_107 e) (ec99905_1511_1_100 e)) (Nat.add ec99905_1511_1_305 ec99905_1511_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_582 e (ec99905_1511_1_100 e) ec99905_1511_1_305 ec99905_1511_1_314 (ec99905_1511_1_634 e) (ec99905_1511_1_569 e ec99905_1511_1_112 (ec99905_1511_1_100 e) (ec99905_1511_1_478 e) (ec99905_1511_1_631 e))

private theorem ec99905_1511_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_503 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_457 ec99905_1511_1_503) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_457 ec99905_1511_1_503 Bool.false Bool.false (ec99905_1511_1_714 e)

private theorem ec99905_1511_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_451 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_455 ec99905_1511_1_451) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_455 ec99905_1511_1_451 Bool.false Bool.false (ec99905_1511_1_715 e)

private theorem ec99905_1511_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_1511_1_213 e) (ec99905_1511_1_308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_303 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_654 e (ec99905_1511_1_629 e)

private theorem ec99905_1511_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 112) ec99905_1511_1_249 (Nat.add (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec99905_1511_1_288) ec99905_1511_1_367)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) s → @LE.le Real Real.instLE (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) ec99905_1511_1_367 (Nat.mul (nat_lit 2) ec99905_1511_1_288) (ec99905_1511_1_619 e) (ec99905_1511_1_678 e)

private theorem ec99905_1511_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 112) ec99905_1511_1_249 (Nat.add (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec99905_1511_1_288) ec99905_1511_1_367)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) s → @LE.le Real Real.instLE (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_721 e (nat_lit 0)

private theorem ec99905_1511_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) s → @LE.le Real Real.instLE (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_722 e ((by decide +kernel))

private theorem ec99905_1511_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) Bool.true → @LE.le Real Real.instLE (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_723 e Bool.true

private theorem ec99905_1511_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_1511_1_73 (ec99905_1511_1_210 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_272 ec99905_1511_1_342) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_669 e (ec99905_1511_1_627 e)

private theorem ec99905_1511_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_210 e) ec99905_1511_1_60) (Nat.add ec99905_1511_1_342 ec99905_1511_1_277) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_573 e (ec99905_1511_1_210 e) ec99905_1511_1_60 ec99905_1511_1_342 ec99905_1511_1_277 (ec99905_1511_1_627 e) (ec99905_1511_1_663 e)

private theorem ec99905_1511_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_44 e) (ec99905_1511_1_8 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_343 ec99905_1511_1_284) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_44 e) (ec99905_1511_1_8 e) ec99905_1511_1_343 ec99905_1511_1_284 (ec99905_1511_1_597 e ec99905_1511_1_178 (ec99905_1511_1_44 e) (ec99905_1511_1_564 e) (ec99905_1511_1_623 e)) (ec99905_1511_1_673 e)

private theorem ec99905_1511_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_343 ec99905_1511_1_284) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_727 e (ec99905_1511_1_22 e)

private theorem ec99905_1511_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_1511_1_100 e) (ec99905_1511_1_35 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_316 ec99905_1511_1_271) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_574 e (ec99905_1511_1_100 e) (ec99905_1511_1_35 e) ec99905_1511_1_316 ec99905_1511_1_271 (ec99905_1511_1_570 e ec99905_1511_1_112 (ec99905_1511_1_100 e) (ec99905_1511_1_478 e) (ec99905_1511_1_631 e)) (ec99905_1511_1_644 e)

private theorem ec99905_1511_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_174 e)) (ec99905_1511_1_260 ec99905_1511_1_236) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (Nat.add (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Nat.mul (Nat.succ n) (Nat.add (ec99905_1511_1_260 ec99905_1511_1_236) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) Bool.true → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296) (ec99905_1511_1_260 ec99905_1511_1_236) (ec99905_1511_1_716 e)

private theorem ec99905_1511_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_1511_1_181 e) (ec99905_1511_1_423 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_357 ec99905_1511_1_267) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_600 e (ec99905_1511_1_181 e) (ec99905_1511_1_423 e) ec99905_1511_1_357 ec99905_1511_1_267 (ec99905_1511_1_597 e ec99905_1511_1_191 (ec99905_1511_1_181 e) (ec99905_1511_1_565 e) (ec99905_1511_1_620 e)) (ec99905_1511_1_687 e)

private theorem ec99905_1511_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_433) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_433 Bool.false (nat_lit 1) (ec99905_1511_1_728 e)

private theorem ec99905_1511_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_515 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_441 ec99905_1511_1_515) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_441 ec99905_1511_1_515 Bool.false Bool.false (ec99905_1511_1_732 e)

private theorem ec99905_1511_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_316 ec99905_1511_1_271) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_729 e (ec99905_1511_1_26 (nat_lit 0) (ec99905_1511_1_70 e) (ec99905_1511_1_8 e) (ec99905_1511_1_549 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) (Nat.add ec99905_1511_1_192 ec99905_1511_1_214) (ec99905_1511_1_70 e) (ec99905_1511_1_8 e) (ec99905_1511_1_61 ec99905_1511_1_34) (ec99905_1511_1_69 ec99905_1511_1_13) (ec99905_1511_1_324 e ec99905_1511_1_34 (ec99905_1511_1_70 e) (ec99905_1511_1_180 e) (ec99905_1511_1_328 e)) (ec99905_1511_1_327 e ec99905_1511_1_13 (ec99905_1511_1_8 e) (ec99905_1511_1_110 e) (ec99905_1511_1_493 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1511_1_321 e) ec99905_1511_1_192 ec99905_1511_1_214 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_1511_1_321 e) (ec99905_1511_1_44 e) (ec99905_1511_1_8 e) ec99905_1511_1_87 ec99905_1511_1_117 (ec99905_1511_1_327 e (nat_lit 1) (ec99905_1511_1_44 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_1511_1_516 e)) (ec99905_1511_1_324 e ec99905_1511_1_13 (ec99905_1511_1_8 e) (ec99905_1511_1_110 e) (ec99905_1511_1_493 e)) (ec99905_1511_1_22 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1511_1_321 e) (ec99905_1511_1_70 e) (ec99905_1511_1_44 e) ec99905_1511_1_131 ec99905_1511_1_81 (ec99905_1511_1_327 e ec99905_1511_1_34 (ec99905_1511_1_70 e) (ec99905_1511_1_180 e) (ec99905_1511_1_328 e)) (ec99905_1511_1_324 e (nat_lit 1) (ec99905_1511_1_44 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_1511_1_516 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_1511_1_45 e) (ec99905_1511_1_19 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.n_le (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_217 e) (ec99905_1511_1_45 e) (ec99905_1511_1_227 e) (ec99905_1511_1_84 e)))))))

private theorem ec99905_1511_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_320 e) (ec99905_1511_1_109 e (ec99905_1511_1_244 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_350 ec99905_1511_1_450) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_577 e (ec99905_1511_1_320 e) (ec99905_1511_1_109 e (ec99905_1511_1_244 e)) ec99905_1511_1_350 ec99905_1511_1_450 (ec99905_1511_1_570 e ec99905_1511_1_166 (ec99905_1511_1_320 e) (ec99905_1511_1_534 e) (ec99905_1511_1_624 e)) (ec99905_1511_1_690 e)

private theorem ec99905_1511_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) (Nat.add ec99905_1511_1_313 ec99905_1511_1_297) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_601 e (ec99905_1511_1_106 e) (ec99905_1511_1_240 e) ec99905_1511_1_313 ec99905_1511_1_297 (ec99905_1511_1_596 e ec99905_1511_1_138 (ec99905_1511_1_106 e) (ec99905_1511_1_551 e) (ec99905_1511_1_633 e)) (ec99905_1511_1_657 e)

private theorem ec99905_1511_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_413) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_413 Bool.false (nat_lit 32767999) (ec99905_1511_1_734 e ec_h0)

private theorem ec99905_1511_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (Nat.add (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Nat.mul (Nat.succ n) (Nat.add (ec99905_1511_1_260 ec99905_1511_1_236) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) Bool.true → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_730 e (ec99905_1511_1_570 e ec99905_1511_1_236 (ec99905_1511_1_174 e) (ec99905_1511_1_560 e) (ec99905_1511_1_610 e))

private theorem ec99905_1511_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (Nat.add (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Nat.mul (Nat.succ (nat_lit 32767999)) (Nat.add (ec99905_1511_1_260 ec99905_1511_1_236) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) Bool.true → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_738 e (nat_lit 32767999)

private theorem ec99905_1511_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) Bool.true → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_739 e ((by decide +kernel))

private theorem ec99905_1511_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_350 ec99905_1511_1_450) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_735 e ((ec99905_1511_1_286 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_1511_1_286 e).1 (ec99905_1511_1_402 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_240 e) (ec99905_1511_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_213 e) (ec99905_1511_1_240 e) (ec99905_1511_1_558 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) (ec99905_1511_1_141 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_1511_1_239 e) (ec99905_1511_1_240 e) (ec99905_1511_1_386 e)))))

private theorem ec99905_1511_1_742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_294 ec99905_1511_1_304) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_668 e (ec99905_1511_1_641 e)

private theorem ec99905_1511_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_294 ec99905_1511_1_304) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_742 e (ec99905_1511_1_141 e)

private theorem ec99905_1511_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_1511_1_206 ec99905_1511_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_298 ec99905_1511_1_279) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_653 e (ec99905_1511_1_661 e)

private theorem ec99905_1511_1_745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_298 ec99905_1511_1_279) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_744 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_1511_1_746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_507 Bool.false (nat_lit 32767999) (ec99905_1511_1_741 e ec_h0)

private theorem ec99905_1511_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_414) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_414 Bool.false (nat_lit 1) (ec99905_1511_1_743 e)

private theorem ec99905_1511_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 655359)) ec99905_1511_1_406) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_578 e ec99905_1511_1_406 Bool.true (nat_lit 655359) (ec99905_1511_1_745 e)

private theorem ec99905_1511_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_311 e) (ec99905_1511_1_319 e)) (Nat.add ec99905_1511_1_255 ec99905_1511_1_323) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_701 e (ec99905_1511_1_596 e ec99905_1511_1_143 (ec99905_1511_1_319 e) (ec99905_1511_1_554 e) (ec99905_1511_1_630 e))

private theorem ec99905_1511_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_275 ec99905_1511_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_711 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_1511_1_425 e) (ec99905_1511_1_437 e) (ec99905_1511_1_432 e (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_438 e) (ec99905_1511_1_425 e) (ec99905_1511_1_428 e (ec99905_1511_1_438 e) (ec99905_1511_1_432 e (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_426 e) (ec99905_1511_1_425 e) (ec99905_1511_1_428 e (ec99905_1511_1_426 e) (ec99905_1511_1_613 e))) (ec99905_1511_1_612 e)))) (ec99905_1511_1_618 e)))

private theorem ec99905_1511_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_517 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_421 ec99905_1511_1_517) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_421 ec99905_1511_1_517 Bool.false Bool.false (ec99905_1511_1_747 e)

private theorem ec99905_1511_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_1511_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_210 e) ec99905_1511_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_373 ec99905_1511_1_420) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_580 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_1511_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_210 e) ec99905_1511_1_60) ec99905_1511_1_373 ec99905_1511_1_420 (ec99905_1511_1_579 e (ec99905_1511_1_233 e) ec99905_1511_1_363 (nat_lit 65536) (ec99905_1511_1_570 e ec99905_1511_1_196 (ec99905_1511_1_233 e) (ec99905_1511_1_553 e) (ec99905_1511_1_621 e))) (ec99905_1511_1_726 e)

private theorem ec99905_1511_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_373 ec99905_1511_1_420) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_752 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_1511_1_210 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_1511_1_41 e) ec99905_1511_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec99905_1511_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_442) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_442 Bool.false (nat_lit 1) (ec99905_1511_1_750 e)

private theorem ec99905_1511_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_485 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_506 ec99905_1511_1_485) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_506 ec99905_1511_1_485 Bool.true Bool.true (ec99905_1511_1_753 e)

private theorem ec99905_1511_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_303 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_720 e (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec99905_1511_1_68 e) (ec99905_1511_1_70 e) (ec99905_1511_1_239 e) (ec99905_1511_1_213 e) (ec99905_1511_1_308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_213 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_308 e)) (ec99905_1511_1_402 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) (Nat.add ec99905_1511_1_235 ec99905_1511_1_392) (ec99905_1511_1_70 e) (ec99905_1511_1_239 e) (ec99905_1511_1_99 ec99905_1511_1_54) (ec99905_1511_1_97 (nat_lit 1)) (ec99905_1511_1_492 e ec99905_1511_1_54 (ec99905_1511_1_70 e) (ec99905_1511_1_453 e) (ec99905_1511_1_489 e)) (ec99905_1511_1_491 e (nat_lit 1) (ec99905_1511_1_239 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_1511_1_605 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_1511_1_495 e ec99905_1511_1_235 ec99905_1511_1_392 Bool.false Bool.false (ec99905_1511_1_496 e (ec99905_1511_1_240 e) (ec99905_1511_1_239 e) ec99905_1511_1_127 ec99905_1511_1_121 (ec99905_1511_1_491 e ec99905_1511_1_7 (ec99905_1511_1_240 e) (ec99905_1511_1_261 e) (ec99905_1511_1_586 e)) (ec99905_1511_1_492 e (nat_lit 1) (ec99905_1511_1_239 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_1511_1_605 e)) (ec99905_1511_1_386 e)) (ec99905_1511_1_495 e ec99905_1511_1_254 ec99905_1511_1_280 Bool.false Bool.false (ec99905_1511_1_496 e (ec99905_1511_1_213 e) (ec99905_1511_1_240 e) ec99905_1511_1_153 ec99905_1511_1_137 (ec99905_1511_1_491 e ec99905_1511_1_27 (ec99905_1511_1_213 e) (ec99905_1511_1_390 e) (ec99905_1511_1_555 e)) (ec99905_1511_1_492 e ec99905_1511_1_7 (ec99905_1511_1_240 e) (ec99905_1511_1_261 e) (ec99905_1511_1_586 e)) (ec99905_1511_1_141 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1511_1_487 e) (ec99905_1511_1_70 e) (ec99905_1511_1_213 e) ec99905_1511_1_165 ec99905_1511_1_148 (ec99905_1511_1_491 e ec99905_1511_1_54 (ec99905_1511_1_70 e) (ec99905_1511_1_453 e) (ec99905_1511_1_489 e)) (ec99905_1511_1_492 e ec99905_1511_1_27 (ec99905_1511_1_213 e) (ec99905_1511_1_390 e) (ec99905_1511_1_555 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec99905_1511_1_70 e) ec99905_1511_1_40 (ec99905_1511_1_68 e) (ec99905_1511_1_70 e) (ec99905_1511_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_190 e) (ec99905_1511_1_70 e) (ec99905_1511_1_190 e) (ec99905_1511_1_85 e ec99905_1511_1_40 (ec99905_1511_1_190 e) ec99905_1511_1_40 (ec99905_1511_1_190 e) (ec99905_1511_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_1511_1_40) (ec99905_1511_1_201 e)) (ec99905_1511_1_78 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_142 e (ec99905_1511_1_68 e)) (ec99905_1511_1_213 e) (ec99905_1511_1_291 e) (ec99905_1511_1_85 e (ec99905_1511_1_68 e) (ec99905_1511_1_190 e) (ec99905_1511_1_198 e) (ec99905_1511_1_291 e) (ec99905_1511_1_78 e) (ec99905_1511_1_89 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_1511_1_68 e) (ec99905_1511_1_190 e) ec99905_1511_1_40 (ec99905_1511_1_190 e) (ec99905_1511_1_201 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_68 e) (ec99905_1511_1_70 e) (ec99905_1511_1_198 e) (ec99905_1511_1_190 e) (ec99905_1511_1_291 e) (ec99905_1511_1_89 e) (ec99905_1511_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_68 e) ec99905_1511_1_40 (ec99905_1511_1_190 e) (ec99905_1511_1_190 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_1511_1_190 e))))) (ec99905_1511_1_549 e ec_h0) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_1511_1_32 e)).2 (ec99905_1511_1_402 e ec_h0))))))))

private theorem ec99905_1511_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_484 ec99905_1511_1_452) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_646 e (ec99905_1511_1_708 e)

private theorem ec99905_1511_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_599 e ec99905_1511_1_439 Bool.false (nat_lit 1) (ec99905_1511_1_756 e ec_h0)

private theorem ec99905_1511_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_444 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_311 e) (ec99905_1511_1_319 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_377 ec99905_1511_1_408) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_444 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_311 e) (ec99905_1511_1_319 e)) ec99905_1511_1_377 ec99905_1511_1_408 (ec99905_1511_1_597 e ec99905_1511_1_237 (ec99905_1511_1_444 e) (ec99905_1511_1_589 e) (ec99905_1511_1_595 e)) (ec99905_1511_1_749 e)

private theorem ec99905_1511_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_234 e) (ec99905_1511_1_109 e (ec99905_1511_1_100 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_299 ec99905_1511_1_424) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_577 e (ec99905_1511_1_234 e) (ec99905_1511_1_109 e (ec99905_1511_1_100 e)) ec99905_1511_1_299 ec99905_1511_1_424 (ec99905_1511_1_570 e ec99905_1511_1_51 (ec99905_1511_1_234 e) (ec99905_1511_1_353 e) (ec99905_1511_1_635 e)) (ec99905_1511_1_717 e)

private theorem ec99905_1511_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_474 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_445 ec99905_1511_1_474) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_603 e ec99905_1511_1_445 ec99905_1511_1_474 Bool.false Bool.true (ec99905_1511_1_758 e ec_h0)

private theorem ec99905_1511_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_299 ec99905_1511_1_424) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_760 e ((ec99905_1511_1_171 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_1511_1_558 e ec_h0))

private theorem ec99905_1511_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_423 e) (ec99905_1511_1_434 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_266 ec99905_1511_1_278) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_695 e (ec99905_1511_1_680 e)

private theorem ec99905_1511_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_266 ec99905_1511_1_278) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_763 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_1511_1_418 e) (ec99905_1511_1_425 e) (ec99905_1511_1_405 e))

private theorem ec99905_1511_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_494) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_494 Bool.false (nat_lit 32767999) (ec99905_1511_1_762 e ec_h0)

private theorem ec99905_1511_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_395 Bool.false (nat_lit 1) (ec99905_1511_1_764 e)

private theorem ec99905_1511_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_508 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_497 ec99905_1511_1_508) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_497 ec99905_1511_1_508 Bool.false Bool.false (ec99905_1511_1_765 e ec_h0)

private theorem ec99905_1511_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_272 ec99905_1511_1_342) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_725 e (ec99905_1511_1_665 e ec_h0)

private theorem ec99905_1511_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_461 ec99905_1511_1_511) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_689 e ec_h0 (ec99905_1511_1_713 e ec_h0)

private theorem ec99905_1511_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767998)) ec99905_1511_1_419) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_419 Bool.true (nat_lit 32767998) (ec99905_1511_1_768 e ec_h0)

private theorem ec99905_1511_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_415 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_427 ec99905_1511_1_415) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_427 ec99905_1511_1_415 Bool.true Bool.false (ec99905_1511_1_770 e ec_h0)

private theorem ec99905_1511_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_289 ec99905_1511_1_409) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_682 e (ec99905_1511_1_748 e)

private theorem ec99905_1511_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_311 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_256 ec99905_1511_1_417) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_702 e (ec99905_1511_1_736 e)

private theorem ec99905_1511_1_774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_479 ec99905_1511_1_403) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_649 e (ec99905_1511_1_766 e)

private theorem ec99905_1511_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_477 ec99905_1511_1_539) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_655 e ec_h0 (ec99905_1511_1_769 e ec_h0)

private theorem ec99905_1511_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_455 ec99905_1511_1_451) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_719 e (ec99905_1511_1_754 e)

private theorem ec99905_1511_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_456 ec99905_1511_1_533) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_712 e (ec99905_1511_1_757 e)

private theorem ec99905_1511_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_562 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_556 ec99905_1511_1_562) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_556 ec99905_1511_1_562 Bool.false Bool.true (ec99905_1511_1_775 e ec_h0)

private theorem ec99905_1511_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_497 ec99905_1511_1_508) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_767 e ec_h0 (ec99905_1511_1_746 e ec_h0)

private theorem ec99905_1511_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_512 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_542 ec99905_1511_1_512) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_542 ec99905_1511_1_512 Bool.false Bool.true (ec99905_1511_1_779 e ec_h0)

private theorem ec99905_1511_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_427 ec99905_1511_1_415) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_771 e ec_h0 (ec99905_1511_1_737 e ec_h0)

private theorem ec99905_1511_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_441 ec99905_1511_1_515) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_733 e (ec99905_1511_1_774 e)

private theorem ec99905_1511_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_543 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_541 ec99905_1511_1_543) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_541 ec99905_1511_1_543 Bool.false Bool.false (ec99905_1511_1_782 e)

private theorem ec99905_1511_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_506 ec99905_1511_1_485) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_755 e (ec99905_1511_1_772 e)

private theorem ec99905_1511_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_538 ec99905_1511_1_548) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_538 ec99905_1511_1_548 Bool.true Bool.false (ec99905_1511_1_784 e)

private theorem ec99905_1511_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_421 ec99905_1511_1_517) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_751 e (ec99905_1511_1_776 e)

private theorem ec99905_1511_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_538 ec99905_1511_1_548) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_785 e (ec99905_1511_1_777 e)

private theorem ec99905_1511_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_542 ec99905_1511_1_512) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_780 e ec_h0 (ec99905_1511_1_781 e ec_h0)

private theorem ec99905_1511_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_606 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_584 ec99905_1511_1_606 Bool.true Bool.true (ec99905_1511_1_787 e)

private theorem ec99905_1511_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_541 ec99905_1511_1_543) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_783 e (ec99905_1511_1_786 e)

private theorem ec99905_1511_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_590 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_583 ec99905_1511_1_590 Bool.false Bool.true (ec99905_1511_1_790 e)

private theorem ec99905_1511_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_556 ec99905_1511_1_562) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_778 e ec_h0 (ec99905_1511_1_788 e ec_h0)

private theorem ec99905_1511_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_789 e (ec99905_1511_1_792 e ec_h0)

private theorem ec99905_1511_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_740 e (ec99905_1511_1_793 e ec_h0)

private theorem ec99905_1511_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_156 e) (ec99905_1511_1_318 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_156 e) (ec99905_1511_1_318 e)) (ec99905_1511_1_174 e) (ec99905_1511_1_401 e) (ec99905_1511_1_26 (nat_lit 2) (ec99905_1511_1_156 e) (ec99905_1511_1_308 e) (ec99905_1511_1_446 e ec_h0)) (ec99905_1511_1_794 e ec_h0)

private theorem ec99905_1511_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_1511_1_318 e) (ec99905_1511_1_156 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_1511_1_156 e) (ec99905_1511_1_318 e) (ec99905_1511_1_795 e ec_h0)

private theorem ec99905_1511_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_346 ec99905_1511_1_367) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_670 e (ec99905_1511_1_796 e ec_h0)

private theorem ec99905_1511_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_445 ec99905_1511_1_474) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_761 e ec_h0 (ec99905_1511_1_797 e ec_h0)

private theorem ec99905_1511_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e)) → @LT.lt Real Real.instLT (ec99905_1511_1_161 e) (ec99905_1511_1_418 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_1511_1_418 e) (ec99905_1511_1_161 e) h

private theorem ec99905_1511_1_800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_437 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_425 e) (ec99905_1511_1_426 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_418 e) (ec99905_1511_1_425 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_161 e) (ec99905_1511_1_418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_161 e) (ec99905_1511_1_170 e)) (ec99905_1511_1_799 e h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_1511_1_418 e) (ec99905_1511_1_425 e) (ec99905_1511_1_405 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_1511_1_425 e) (ec99905_1511_1_426 e) (ec99905_1511_1_613 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) (ec99905_1511_1_612 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) (ec99905_1511_1_618 e))

private theorem ec99905_1511_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) (Nat.add ec99905_1511_1_499 ec99905_1511_1_540) (ec99905_1511_1_660 e (ec99905_1511_1_525 e ec99905_1511_1_505 ec99905_1511_1_500 Bool.false Bool.true (ec99905_1511_1_525 e ec99905_1511_1_381 ec99905_1511_1_416 Bool.false Bool.false (ec99905_1511_1_529 e ec99905_1511_1_361 Bool.false (nat_lit 99) (ec99905_1511_1_526 e (ec99905_1511_1_243 e) (ec99905_1511_1_64 e) ec99905_1511_1_195 ec99905_1511_1_258 (ec99905_1511_1_520 e ec99905_1511_1_28 (ec99905_1511_1_243 e) (ec99905_1511_1_189 e) (ec99905_1511_1_609 e)) (ec99905_1511_1_521 e ec99905_1511_1_130 (ec99905_1511_1_64 e) (ec99905_1511_1_510 e) (ec99905_1511_1_524 e)) (ec99905_1511_1_391 e ec_h0))) (ec99905_1511_1_529 e ec99905_1511_1_412 Bool.false (nat_lit 99) (ec99905_1511_1_530 e (ec99905_1511_1_140 e) (ec99905_1511_1_174 e) ec99905_1511_1_352 ec99905_1511_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_1511_1_523 e) (ec99905_1511_1_64 e) (ec99905_1511_1_35 e) ec99905_1511_1_253 ec99905_1511_1_164 (ec99905_1511_1_520 e ec99905_1511_1_130 (ec99905_1511_1_64 e) (ec99905_1511_1_510 e) (ec99905_1511_1_524 e)) (ec99905_1511_1_520 e (nat_lit 1) (ec99905_1511_1_35 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820648800)) (ec99905_1511_1_614 e))) (ec99905_1511_1_521 e ec99905_1511_1_115 (ec99905_1511_1_174 e) (ec99905_1511_1_488 e) (ec99905_1511_1_587 e)) (ec99905_1511_1_480 e ec_h0)))) (ec99905_1511_1_704 e ec_h0 (ec99905_1511_1_529 e ec99905_1511_1_407 Bool.false (nat_lit 99) (ec99905_1511_1_526 e (ec99905_1511_1_174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_35 e) ec99905_1511_1_208) ec99905_1511_1_246 ec99905_1511_1_325 (ec99905_1511_1_520 e ec99905_1511_1_115 (ec99905_1511_1_174 e) (ec99905_1511_1_488 e) (ec99905_1511_1_587 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_1511_1_523 e) (ec99905_1511_1_35 e) ec99905_1511_1_208 ec99905_1511_1_160 ec99905_1511_1_231 (ec99905_1511_1_521 e (nat_lit 1) (ec99905_1511_1_35 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820648800)) (ec99905_1511_1_614 e)) (ec99905_1511_1_527 e ec99905_1511_1_193 ec99905_1511_1_205 (nat_lit 1) (ec99905_1511_1_521 e ec99905_1511_1_57 ec99905_1511_1_193 (ec99905_1511_1_380 e) (ec99905_1511_1_608 e)))) (ec99905_1511_1_26 (nat_lit 1) (ec99905_1511_1_156 e) (ec99905_1511_1_8 e) (ec99905_1511_1_446 e ec_h0) (ec99905_1511_1_724 e (ec99905_1511_1_791 e (ec99905_1511_1_603 e ec99905_1511_1_552 ec99905_1511_1_550 Bool.true Bool.true (ec99905_1511_1_603 e ec99905_1511_1_436 ec99905_1511_1_536 Bool.true Bool.false (ec99905_1511_1_599 e ec99905_1511_1_422 Bool.true (nat_lit 1) (ec99905_1511_1_731 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_1511_1_161 e) (ec99905_1511_1_418 e) (ec99905_1511_1_799 e h) (ec99905_1511_1_170 e)))) (ec99905_1511_1_718 e (ec99905_1511_1_599 e ec99905_1511_1_501 Bool.false (nat_lit 1) (ec99905_1511_1_759 e ((ec99905_1511_1_429 e).2.2.2.2.1 (ec99905_1511_1_800 e h)))))) (ec99905_1511_1_603 e ec99905_1511_1_486 ec99905_1511_1_519 Bool.false Bool.true (ec99905_1511_1_599 e ec99905_1511_1_483 Bool.false (nat_lit 1) (ec99905_1511_1_773 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_1511_1_72 e) (ec99905_1511_1_212 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_1511_1_302 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_302 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_1511_1_437 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_302 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_309 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_437 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_1511_1_429 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_310 e) (ec99905_1511_1_309 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_1511_1_293 e)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_1511_1_310 e) (ec99905_1511_1_309 e) (ec99905_1511_1_242 e)))) (ec99905_1511_1_800 e h)))))) (ec99905_1511_1_798 e ec_h0))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma idle_size_s841_oai :
    (Fintype.card e.Idle : ℝ) ≤ exp (e.k * e.ℓ) := by
  have eq : Fintype.card e.Clock = (e.n ^ Fintype.card e.B) ^ Fintype.card e.B := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card]
  unfold Idle
  rw [Fintype.card_prod, Fintype.card_prod, eq, Fintype.card_fun, ZMod.card]
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e)) (ec99905_1511_1_801 e ec_h0)))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_s841_oai
