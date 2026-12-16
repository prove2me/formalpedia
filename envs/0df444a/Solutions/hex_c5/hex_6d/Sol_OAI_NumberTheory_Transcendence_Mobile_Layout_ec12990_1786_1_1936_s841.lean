-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1936_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:59:59.0416+00:00
-- url     : https://prove2.me/submissions/4286a045-d26a-41a6-9475-bbb3e14cae5e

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
import Definitions.hex_e2.hex_c5.Def_OAIQ841OZ022
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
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

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}

section Demo

private theorem ec12990_1786_1_21 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec12990_1786_1_31 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_21 e ec_h0).2

private theorem ec12990_1786_1_32 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_21 e ec_h0).1

private theorem ec12990_1786_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_31 e ec_h0).1

private theorem ec12990_1786_1_37 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_31 e ec_h0).2

private theorem ec12990_1786_1_38 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_37 e ec_h0).2

private theorem ec12990_1786_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_37 e ec_h0).1

private theorem ec12990_1786_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec12990_1786_1_5 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec12990_1786_1_5 e)).1

private theorem ec12990_1786_1_43 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec12990_1786_1_81 :
    @Eq Real ec12990_1786_1_65 ec12990_1786_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec12990_1786_1_65

private theorem ec12990_1786_1_111 :
    ∀ (y : Real), @LE.le Real Real.instLE ec12990_1786_1_65 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec12990_1786_1_65 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_1786_1_65

private theorem ec12990_1786_1_123 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_127 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_134 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec12990_1786_1_115 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec12990_1786_1_115 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec12990_1786_1_115

private theorem ec12990_1786_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_141 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec12990_1786_1_89 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s ec12990_1786_1_89 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec12990_1786_1_71 e) ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_71 e) ec12990_1786_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec12990_1786_1_71 e) ec12990_1786_1_65

private theorem ec12990_1786_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_76 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_76 e) ec12990_1786_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_76 e) ec12990_1786_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1786_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_76 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_76 e) → @LE.le Real Real.instLE (ec12990_1786_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_76 e) ec12990_1786_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_1786_1_76 e) ec12990_1786_1_50 ((by decide +kernel))).2

private theorem ec12990_1786_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_28 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (ec12990_1786_1_28 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec12990_1786_1_39 e ec_h0)

private theorem ec12990_1786_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_72 e) ec12990_1786_1_42)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_72 e) ec12990_1786_1_42)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1786_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_72 e) → @LE.le Real Real.instLE (ec12990_1786_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_72 e) ec12990_1786_1_42) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_1786_1_72 e) ec12990_1786_1_42 ((by decide +kernel))).2

private theorem ec12990_1786_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_111 (ec12990_1786_1_28 e) (ec12990_1786_1_39 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec12990_1786_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_76 e) ec12990_1786_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1786_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_76 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_228 e).2.1

private theorem ec12990_1786_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_72 e) ec12990_1786_1_42)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1786_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_72 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_230 e).2.1

private theorem ec12990_1786_1_258 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_1786_1_251)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_1786_1_251)) ec12990_1786_1_251) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec12990_1786_1_251

private theorem ec12990_1786_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec12990_1786_1_255 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec12990_1786_1_255 e)

private theorem ec12990_1786_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_255 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec12990_1786_1_255 e)

private theorem ec12990_1786_1_264 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_1786_1_251) :=
  ec12990_1786_1_258.1

private theorem ec12990_1786_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1786_1_281 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_1786_1_281 e))) (ec12990_1786_1_281 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec12990_1786_1_281 e)

private theorem ec12990_1786_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_1786_1_281 e))) (ec12990_1786_1_281 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_292 e).2

private theorem ec12990_1786_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1786_1_281 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_292 e).1

private theorem ec12990_1786_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LT.lt Real Real.instLT (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)

private theorem ec12990_1786_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_319 e).2.2.2.2

private theorem ec12990_1786_1_343 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec12990_1786_1_254) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) ec12990_1786_1_65)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec12990_1786_1_254 ec12990_1786_1_65 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 3))

private theorem ec12990_1786_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_281 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec12990_1786_1_281 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec12990_1786_1_72 e) ec12990_1786_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1

private theorem ec12990_1786_1_403 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 ec12990_1786_1_55 ec12990_1786_1_370 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370

private theorem ec12990_1786_1_404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370

private theorem ec12990_1786_1_405 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370

private theorem ec12990_1786_1_412 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377

private theorem ec12990_1786_1_413 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 ec12990_1786_1_57 ec12990_1786_1_377 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377

private theorem ec12990_1786_1_414 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377

private theorem ec12990_1786_1_417 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_1786_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_1786_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec12990_1786_1_411

private theorem ec12990_1786_1_420 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_1786_1_411 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_1786_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec12990_1786_1_411

private theorem ec12990_1786_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)

private theorem ec12990_1786_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) ec12990_1786_1_53 (ec12990_1786_1_401 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)

private theorem ec12990_1786_1_451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)

private theorem ec12990_1786_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec12990_1786_1_323 e) ec12990_1786_1_254) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_323 e) ec12990_1786_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec12990_1786_1_323 e) ec12990_1786_1_254

private theorem ec12990_1786_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_484 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec12990_1786_1_484 e)

private theorem ec12990_1786_1_494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec12990_1786_1_484 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_484 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec12990_1786_1_484 e)

private theorem ec12990_1786_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_89 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_127 (ec12990_1786_1_435 e)

private theorem ec12990_1786_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_89 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_123 (ec12990_1786_1_435 e)

private theorem ec12990_1786_1_505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) ec12990_1786_1_89 (ec12990_1786_1_435 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_151 (ec12990_1786_1_435 e)

private theorem ec12990_1786_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_140 (ec12990_1786_1_435 e)

private theorem ec12990_1786_1_514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_510 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_1786_1_510 e)

private theorem ec12990_1786_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_510 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_510 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_510 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1786_1_510 e)

private theorem ec12990_1786_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_293 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_76 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_1786_1_293 e) (ec12990_1786_1_76 e) (ec12990_1786_1_33 e ec_h0) (ec12990_1786_1_295 e)

private theorem ec12990_1786_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_97 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)

private theorem ec12990_1786_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) ec12990_1786_1_97 (ec12990_1786_1_480 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)

private theorem ec12990_1786_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec12990_1786_1_323 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec12990_1786_1_28 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec12990_1786_1_323 e) (ec12990_1786_1_28 e) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec12990_1786_1_253 (ec12990_1786_1_28 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2)))

private theorem ec12990_1786_1_553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)

private theorem ec12990_1786_1_556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_97 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)

private theorem ec12990_1786_1_557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_86 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)

private theorem ec12990_1786_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_86 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)

private theorem ec12990_1786_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) ec12990_1786_1_86 (ec12990_1786_1_495 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)

private theorem ec12990_1786_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)

private theorem ec12990_1786_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_570 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_570 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1786_1_570 e)

private theorem ec12990_1786_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_108 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_114 (ec12990_1786_1_108 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_1786_1_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec12990_1786_1_114 ec12990_1786_1_65 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec12990_1786_1_54))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec12990_1786_1_54 (ec12990_1786_1_51 e) (ec12990_1786_1_38 e ec_h0).1).1

private theorem ec12990_1786_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_583 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec12990_1786_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec12990_1786_1_583 e)

private theorem ec12990_1786_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LT.lt Real Real.instLT (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LE.le Real Real.instLE (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)

private theorem ec12990_1786_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) ec12990_1786_1_143 (ec12990_1786_1_670 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)

private theorem ec12990_1786_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)

private theorem ec12990_1786_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_143 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)

private theorem ec12990_1786_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_143 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)

private theorem ec12990_1786_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_108 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_72 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_1786_1_108 e) (ec12990_1786_1_72 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec12990_1786_1_51 e) (ec12990_1786_1_25 e) (ec12990_1786_1_38 e ec_h0).2) (ec12990_1786_1_582 e ec_h0)

private theorem ec12990_1786_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_761 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 ec12990_1786_1_18 ec12990_1786_1_177 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 ec12990_1786_1_18 ec12990_1786_1_254 ec12990_1786_1_177 ec12990_1786_1_403

private theorem ec12990_1786_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_319 e).1 ((ec12990_1786_1_228 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_293 e) (ec12990_1786_1_76 e) (ec12990_1786_1_295 e) (ec12990_1786_1_33 e ec_h0))) (ec12990_1786_1_229 e ec_h0)

private theorem ec12990_1786_1_773 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 ec12990_1786_1_29 ec12990_1786_1_176 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 ec12990_1786_1_29 ec12990_1786_1_270 ec12990_1786_1_176 ec12990_1786_1_413

private theorem ec12990_1786_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) ec12990_1786_1_89 (ec12990_1786_1_766 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_151 (ec12990_1786_1_766 e)

private theorem ec12990_1786_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_140 (ec12990_1786_1_766 e)

private theorem ec12990_1786_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_89 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_127 (ec12990_1786_1_766 e)

private theorem ec12990_1786_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_89 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_123 (ec12990_1786_1_766 e)

private theorem ec12990_1786_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_780 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_780 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_780 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1786_1_780 e)

private theorem ec12990_1786_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_780 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_1786_1_780 e)

private theorem ec12990_1786_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) ec12990_1786_1_13 (ec12990_1786_1_360 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) ec12990_1786_1_13 (ec12990_1786_1_28 e) (ec12990_1786_1_360 e) (ec12990_1786_1_439 e)

private theorem ec12990_1786_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)

private theorem ec12990_1786_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)

private theorem ec12990_1786_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)

private theorem ec12990_1786_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) ec12990_1786_1_124 (ec12990_1786_1_799 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)

private theorem ec12990_1786_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_820 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_820 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_820 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1786_1_820 e)

private theorem ec12990_1786_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_820 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_820 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_820 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1786_1_820 e)

private theorem ec12990_1786_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_329 e).2.2.2.2.2.2.1 (ec12990_1786_1_770 e ec_h0)

private theorem ec12990_1786_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) ec12990_1786_1_53 (ec12990_1786_1_375 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_508 e ec12990_1786_1_53 (ec12990_1786_1_71 e) (ec12990_1786_1_375 e) (ec12990_1786_1_505 e)

private theorem ec12990_1786_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_820 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) ec12990_1786_1_184 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_820 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_65)) (Nat.mul n ec12990_1786_1_184) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1786_1_820 e) ec12990_1786_1_65 ec12990_1786_1_184

private theorem ec12990_1786_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) ec12990_1786_1_41 (ec12990_1786_1_422 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_553 e ec12990_1786_1_41 (ec12990_1786_1_28 e) (ec12990_1786_1_422 e) (ec12990_1786_1_549 e)

private theorem ec12990_1786_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) ec12990_1786_1_45 (ec12990_1786_1_391 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_566 e ec12990_1786_1_45 (ec12990_1786_1_122 e) (ec12990_1786_1_391 e) (ec12990_1786_1_561 e)

private theorem ec12990_1786_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) ec12990_1786_1_13 ec12990_1786_1_185 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_508 e ec12990_1786_1_13 (ec12990_1786_1_255 e) ec12990_1786_1_185 (ec12990_1786_1_851 e)

private theorem ec12990_1786_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) ec12990_1786_1_87 (ec12990_1786_1_489 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_712 e ec12990_1786_1_87 ec12990_1786_1_270 (ec12990_1786_1_489 e) (ec12990_1786_1_711 e)

private theorem ec12990_1786_1_966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) ec12990_1786_1_26 ec12990_1786_1_171 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_553 e ec12990_1786_1_26 (ec12990_1786_1_323 e) ec12990_1786_1_171 (ec12990_1786_1_888 e)

private theorem ec12990_1786_1_967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) ec12990_1786_1_20 (ec12990_1786_1_333 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_566 e ec12990_1786_1_20 ec12990_1786_1_65 (ec12990_1786_1_333 e) (ec12990_1786_1_892 e)

private theorem ec12990_1786_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) ec12990_1786_1_53 (ec12990_1786_1_701 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_781 e ec12990_1786_1_53 ec12990_1786_1_254 (ec12990_1786_1_701 e) (ec12990_1786_1_779 e)

private theorem ec12990_1786_1_1005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) ec12990_1786_1_80 (ec12990_1786_1_743 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_822 e ec12990_1786_1_80 ec12990_1786_1_254 (ec12990_1786_1_743 e) (ec12990_1786_1_823 e)

private theorem ec12990_1786_1_1009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) ec12990_1786_1_48 (ec12990_1786_1_397 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_712 e ec12990_1786_1_48 ec12990_1786_1_113 (ec12990_1786_1_397 e) (ec12990_1786_1_963 e)

private theorem ec12990_1786_1_1036 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)) ec12990_1786_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_143 ec12990_1786_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_717 e ec12990_1786_1_30 ec12990_1786_1_65 (ec12990_1786_1_332 e) (ec12990_1786_1_1009 e)

private theorem ec12990_1786_1_1037 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) ec12990_1786_1_30 (ec12990_1786_1_332 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_712 e ec12990_1786_1_30 ec12990_1786_1_65 (ec12990_1786_1_332 e) (ec12990_1786_1_1009 e)

private theorem ec12990_1786_1_1042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) ec12990_1786_1_13 (ec12990_1786_1_525 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_781 e ec12990_1786_1_13 (ec12990_1786_1_323 e) (ec12990_1786_1_525 e) (ec12990_1786_1_999 e)

private theorem ec12990_1786_1_1043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_314 (ec12990_1786_1_1038 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)

private theorem ec12990_1786_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)

private theorem ec12990_1786_1_1047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_314 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)

private theorem ec12990_1786_1_1048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)

private theorem ec12990_1786_1_1049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1054 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) ec12990_1786_1_65 ec12990_1786_1_322 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_65) (Nat.mul n ec12990_1786_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1056 e ec12990_1786_1_65 ec12990_1786_1_322

private theorem ec12990_1786_1_1065 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) ec12990_1786_1_63 (ec12990_1786_1_602 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_822 e ec12990_1786_1_63 (ec12990_1786_1_323 e) (ec12990_1786_1_602 e) (ec12990_1786_1_1005 e)

private theorem ec12990_1786_1_1080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) ec12990_1786_1_0 ec12990_1786_1_180 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_822 e ec12990_1786_1_0 (ec12990_1786_1_484 e) ec12990_1786_1_180 (ec12990_1786_1_1065 e)

private theorem ec12990_1786_1_1091 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_819 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec12990_1786_1_1080 e)

private theorem ec12990_1786_1_1119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_419 (ec12990_1786_1_1102 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)

private theorem ec12990_1786_1_1120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)

private theorem ec12990_1786_1_1121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)

private theorem ec12990_1786_1_1122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)

private theorem ec12990_1786_1_1124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_65 ec12990_1786_1_432 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_65) (Nat.mul n ec12990_1786_1_432) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1128 e ec12990_1786_1_65 ec12990_1786_1_432

private theorem ec12990_1786_1_1165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_299 (ec12990_1786_1_1031 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_299 (ec12990_1786_1_112 e) (ec12990_1786_1_1031 e) (ec12990_1786_1_1043 e)

private theorem ec12990_1786_1_1168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_255 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_141 (ec12990_1786_1_435 e) (ec12990_1786_1_227 ec12990_1786_1_427) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_255 e) (nat_lit 0) ec12990_1786_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec12990_1786_1_510 e)) (ec12990_1786_1_500 e ec12990_1786_1_13 (ec12990_1786_1_255 e) ec12990_1786_1_185 (ec12990_1786_1_851 e)) (nat_lit 0) ((by decide +kernel)) (ec12990_1786_1_515 e ec12990_1786_1_221 ec12990_1786_1_427 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1786_1_510 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_71 e) (nat_lit 0) ec12990_1786_1_209 (ec12990_1786_1_514 e) (ec12990_1786_1_503 e ec12990_1786_1_53 (ec12990_1786_1_71 e) (ec12990_1786_1_375 e) (ec12990_1786_1_505 e)) (ec12990_1786_1_40 e)) (ec12990_1786_1_515 e ec12990_1786_1_182 ec12990_1786_1_372 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_1786_1_510 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_149 (ec12990_1786_1_514 e) (ec12990_1786_1_503 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_941 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1786_1_510 e) (ec12990_1786_1_206 e) (ec12990_1786_1_255 e) ec12990_1786_1_276 ec12990_1786_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_1786_1_510 e) (ec12990_1786_1_71 e) ec12990_1786_1_65 ec12990_1786_1_196 ec12990_1786_1_126 (ec12990_1786_1_500 e ec12990_1786_1_53 (ec12990_1786_1_71 e) (ec12990_1786_1_375 e) (ec12990_1786_1_505 e)) (ec12990_1786_1_500 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_941 e))) (ec12990_1786_1_503 e ec12990_1786_1_13 (ec12990_1786_1_255 e) ec12990_1786_1_185 (ec12990_1786_1_851 e)) (ec12990_1786_1_204 e))))

private theorem ec12990_1786_1_1170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_290 (ec12990_1786_1_1007 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_290 (ec12990_1786_1_653 e) (ec12990_1786_1_1007 e) (ec12990_1786_1_1165 e)

private theorem ec12990_1786_1_1174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_408 (ec12990_1786_1_1099 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_408 (ec12990_1786_1_112 e) (ec12990_1786_1_1099 e) (ec12990_1786_1_1119 e)

private theorem ec12990_1786_1_1175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_268 (ec12990_1786_1_1001 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_268 (ec12990_1786_1_155 e) (ec12990_1786_1_1001 e) (ec12990_1786_1_1170 e)

private theorem ec12990_1786_1_1177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_245 (ec12990_1786_1_959 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_245 (ec12990_1786_1_722 e) (ec12990_1786_1_959 e) (ec12990_1786_1_1175 e)

private theorem ec12990_1786_1_1178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_232 (ec12990_1786_1_942 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_232 (ec12990_1786_1_47 e) (ec12990_1786_1_942 e) (ec12990_1786_1_1177 e)

private theorem ec12990_1786_1_1180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_400 (ec12990_1786_1_1093 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_400 (ec12990_1786_1_653 e) (ec12990_1786_1_1093 e) (ec12990_1786_1_1174 e)

private theorem ec12990_1786_1_1181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_217 (ec12990_1786_1_917 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_217 (ec12990_1786_1_297 e) (ec12990_1786_1_917 e) (ec12990_1786_1_1178 e)

private theorem ec12990_1786_1_1182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_195 (ec12990_1786_1_849 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_195 (ec12990_1786_1_364 e) (ec12990_1786_1_849 e) (ec12990_1786_1_1181 e)

private theorem ec12990_1786_1_1183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_484 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_141 (ec12990_1786_1_766 e) (Nat.add ec12990_1786_1_207 ec12990_1786_1_455) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_484 e) (nat_lit 0) ec12990_1786_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec12990_1786_1_780 e)) (ec12990_1786_1_783 e (nat_lit 1) (ec12990_1786_1_484 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_1042 e)) (nat_lit 0) ((by decide +kernel)) (ec12990_1786_1_785 e ec12990_1786_1_207 ec12990_1786_1_455 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_1786_1_780 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_323 e) (nat_lit 0) ec12990_1786_1_166 (ec12990_1786_1_787 e) (ec12990_1786_1_784 e ec12990_1786_1_13 (ec12990_1786_1_323 e) (ec12990_1786_1_525 e) (ec12990_1786_1_999 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) (Nat.add ec12990_1786_1_211 ec12990_1786_1_257) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_323 e) (nat_lit 0) (ec12990_1786_1_68 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec12990_1786_1_447 e)) (ec12990_1786_1_451 e (nat_lit 1) (ec12990_1786_1_323 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_808 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1786_1_447 e) ec12990_1786_1_211 ec12990_1786_1_257 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_1786_1_447 e) ec12990_1786_1_168 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_1786_1_447 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_28 e) (nat_lit 0) ec12990_1786_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_1786_1_447 e)) (ec12990_1786_1_436 e ec12990_1786_1_13 (ec12990_1786_1_28 e) (ec12990_1786_1_360 e) (ec12990_1786_1_439 e)) (ec12990_1786_1_229 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1786_1_447 e) (ec12990_1786_1_60 e) (ec12990_1786_1_323 e) ec12990_1786_1_159 ec12990_1786_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1786_1_447 e) (ec12990_1786_1_28 e) ec12990_1786_1_144 (nat_lit 2) (ec12990_1786_1_451 e ec12990_1786_1_13 (ec12990_1786_1_28 e) (ec12990_1786_1_360 e) (ec12990_1786_1_439 e))) (ec12990_1786_1_436 e (nat_lit 1) (ec12990_1786_1_323 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_808 e)) (ec12990_1786_1_552 e))))) (ec12990_1786_1_785 e ec12990_1786_1_221 ec12990_1786_1_368 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1786_1_780 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_254 (nat_lit 0) ec12990_1786_1_209 (ec12990_1786_1_787 e) (ec12990_1786_1_784 e ec12990_1786_1_53 ec12990_1786_1_254 (ec12990_1786_1_701 e) (ec12990_1786_1_779 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 (Nat.add ec12990_1786_1_188 ec12990_1786_1_250) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_254 (nat_lit 0) (ec12990_1786_1_70 ec12990_1786_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec12990_1786_1_402) (ec12990_1786_1_405 ec12990_1786_1_18 ec12990_1786_1_254 ec12990_1786_1_177 ec12990_1786_1_403) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec12990_1786_1_402 ec12990_1786_1_188 ec12990_1786_1_250 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec12990_1786_1_402 ec12990_1786_1_133 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec12990_1786_1_402 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec12990_1786_1_402) (ec12990_1786_1_404 (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec12990_1786_1_761) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec12990_1786_1_402 ec12990_1786_1_109 ec12990_1786_1_254 ec12990_1786_1_131 ec12990_1786_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec12990_1786_1_402 ec12990_1786_1_65 ec12990_1786_1_99 (nat_lit 3) (ec12990_1786_1_405 (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec12990_1786_1_761)) (ec12990_1786_1_404 ec12990_1786_1_18 ec12990_1786_1_254 ec12990_1786_1_177 ec12990_1786_1_403) ec12990_1786_1_343))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1786_1_780 e) (ec12990_1786_1_453 e) (ec12990_1786_1_484 e) ec12990_1786_1_304 ec12990_1786_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_1786_1_780 e) (ec12990_1786_1_323 e) ec12990_1786_1_254 ec12990_1786_1_160 ec12990_1786_1_196 (ec12990_1786_1_783 e ec12990_1786_1_13 (ec12990_1786_1_323 e) (ec12990_1786_1_525 e) (ec12990_1786_1_999 e)) (ec12990_1786_1_783 e ec12990_1786_1_53 ec12990_1786_1_254 (ec12990_1786_1_701 e) (ec12990_1786_1_779 e))) (ec12990_1786_1_784 e (nat_lit 1) (ec12990_1786_1_484 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_1042 e)) (ec12990_1786_1_452 e))))

private theorem ec12990_1786_1_1185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec12990_1786_1_484 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_484 e) (ec12990_1786_1_1183 e ec_h0))

private theorem ec12990_1786_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_178 (ec12990_1786_1_771 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_178 (ec12990_1786_1_281 e) (ec12990_1786_1_771 e) (ec12990_1786_1_1182 e)

private theorem ec12990_1786_1_1187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (ec12990_1786_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 ec12990_1786_1_178) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1048 e ec12990_1786_1_178 (ec12990_1786_1_281 e) (ec12990_1786_1_771 e) (ec12990_1786_1_1182 e)

private theorem ec12990_1786_1_1189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_389 (ec12990_1786_1_1089 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_389 (ec12990_1786_1_155 e) (ec12990_1786_1_1089 e) (ec12990_1786_1_1180 e)

private theorem ec12990_1786_1_1190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_142 (ec12990_1786_1_671 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_142 (ec12990_1786_1_306 e) (ec12990_1786_1_671 e) (ec12990_1786_1_1186 e)

private theorem ec12990_1786_1_1191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_93 (ec12990_1786_1_488 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_93 ec12990_1786_1_270 (ec12990_1786_1_488 e) (ec12990_1786_1_1190 e)

private theorem ec12990_1786_1_1192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_122 e) ec12990_1786_1_465 → @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_664 ec12990_1786_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1129 e (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) ec12990_1786_1_664 ec12990_1786_1_465 (ec12990_1786_1_1121 e ec12990_1786_1_389 (ec12990_1786_1_155 e) (ec12990_1786_1_1089 e) (ec12990_1786_1_1180 e))

private theorem ec12990_1786_1_1194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_653 e) ec12990_1786_1_678 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) (ec12990_1786_1_653 e)) (Nat.add ec12990_1786_1_667 ec12990_1786_1_678) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_155 e) (ec12990_1786_1_653 e) ec12990_1786_1_667 ec12990_1786_1_678 (ec12990_1786_1_1120 e ec12990_1786_1_389 (ec12990_1786_1_155 e) (ec12990_1786_1_1089 e) (ec12990_1786_1_1180 e))

private theorem ec12990_1786_1_1195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (ec12990_1786_1_122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 ec12990_1786_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1048 e ec12990_1786_1_44 (ec12990_1786_1_122 e) (ec12990_1786_1_394 e) (ec12990_1786_1_1191 e)

private theorem ec12990_1786_1_1196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_44 (ec12990_1786_1_394 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_44 (ec12990_1786_1_122 e) (ec12990_1786_1_394 e) (ec12990_1786_1_1191 e)

private theorem ec12990_1786_1_1197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_122 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_314 ec12990_1786_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1047 e ec12990_1786_1_44 (ec12990_1786_1_122 e) (ec12990_1786_1_394 e) (ec12990_1786_1_1191 e)

private theorem ec12990_1786_1_1198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1786_1_270)) (Nat.mul (nat_lit 100) ec12990_1786_1_373) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1049 e ec12990_1786_1_270 ec12990_1786_1_373 (nat_lit 100) (ec12990_1786_1_1047 e ec12990_1786_1_93 ec12990_1786_1_270 (ec12990_1786_1_488 e) (ec12990_1786_1_1190 e))

private theorem ec12990_1786_1_1199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1786_1_270) (Nat.mul (nat_lit 3) ec12990_1786_1_369) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1056 e ec12990_1786_1_270 ec12990_1786_1_369 (nat_lit 3) (ec12990_1786_1_1048 e ec12990_1786_1_93 ec12990_1786_1_270 (ec12990_1786_1_488 e) (ec12990_1786_1_1190 e))

private theorem ec12990_1786_1_1200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_622 e).1 (ec12990_1786_1_1168 e) (ec12990_1786_1_1183 e ec_h0)

private theorem ec12990_1786_1_1201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_622 e).2.2.2.2.2.2.2.2.2.2.1 (ec12990_1786_1_1200 e ec_h0)

private theorem ec12990_1786_1_1202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec12990_1786_1_647 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec12990_1786_1_28 e))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec12990_1786_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_43 (nat_lit 3) (ec12990_1786_1_647 e) (ec12990_1786_1_28 e) (ec12990_1786_1_1200 e ec_h0)

private theorem ec12990_1786_1_1203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_727) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_727 Bool.false (nat_lit 65535999) (ec12990_1786_1_1051 e (ec12990_1786_1_152 e) (ec12990_1786_1_297 e) ec12990_1786_1_483 ec12990_1786_1_409 (ec12990_1786_1_1049 e (ec12990_1786_1_112 e) ec12990_1786_1_470 (nat_lit 10) (ec12990_1786_1_1047 e ec12990_1786_1_299 (ec12990_1786_1_112 e) (ec12990_1786_1_1031 e) (ec12990_1786_1_1043 e))) (ec12990_1786_1_1048 e ec12990_1786_1_217 (ec12990_1786_1_297 e) (ec12990_1786_1_917 e) (ec12990_1786_1_1178 e)) (ec12990_1786_1_242 e))

private theorem ec12990_1786_1_1204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec12990_1786_1_647 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec12990_1786_1_584 e))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec12990_1786_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_43 (nat_lit 1) (ec12990_1786_1_647 e) (ec12990_1786_1_584 e) (ec12990_1786_1_1200 e ec_h0)

private theorem ec12990_1786_1_1205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_1786_1_647 e) (ec12990_1786_1_52 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_1786_1_647 e) (ec12990_1786_1_52 e)) (ec12990_1786_1_653 e) (ec12990_1786_1_326 e) (ec12990_1786_1_1202 e ec_h0)

private theorem ec12990_1786_1_1209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_3 ec12990_1786_1_181 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_3 (ec12990_1786_1_303 e) ec12990_1786_1_181 (ec12990_1786_1_1196 e)

private theorem ec12990_1786_1_1210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_303 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_314 ec12990_1786_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1047 e ec12990_1786_1_3 (ec12990_1786_1_303 e) ec12990_1786_1_181 (ec12990_1786_1_1196 e)

private theorem ec12990_1786_1_1211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (ec12990_1786_1_303 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 ec12990_1786_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1048 e ec12990_1786_1_3 (ec12990_1786_1_303 e) ec12990_1786_1_181 (ec12990_1786_1_1196 e)

private theorem ec12990_1786_1_1212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1786_1_122 e))) (Nat.mul (nat_lit 1000) ec12990_1786_1_353) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1049 e (ec12990_1786_1_122 e) ec12990_1786_1_353 (nat_lit 1000) (ec12990_1786_1_1197 e)

private theorem ec12990_1786_1_1213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_722 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_383 (ec12990_1786_1_722 e) (ec12990_1786_1_1078 e) (ec12990_1786_1_1189 e)

private theorem ec12990_1786_1_1214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_722 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_383 (ec12990_1786_1_722 e) (ec12990_1786_1_1078 e) (ec12990_1786_1_1189 e)

private theorem ec12990_1786_1_1215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_383 (ec12990_1786_1_1078 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_383 (ec12990_1786_1_722 e) (ec12990_1786_1_1078 e) (ec12990_1786_1_1189 e)

private theorem ec12990_1786_1_1216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) ec12990_1786_1_103 ec12990_1786_1_335 → @LT.lt Real Real.instLT ec12990_1786_1_280 ec12990_1786_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_380 ec12990_1786_1_335) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e ec12990_1786_1_280 ec12990_1786_1_103 ec12990_1786_1_380 ec12990_1786_1_335 (ec12990_1786_1_1198 e)

private theorem ec12990_1786_1_1220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_1786_1_347 (ec12990_1786_1_303 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) (Nat.add ec12990_1786_1_518 ec12990_1786_1_449) ec12990_1786_1_347 (ec12990_1786_1_303 e) (Nat.add ec12990_1786_1_219 ec12990_1786_1_247) (ec12990_1786_1_153 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_1786_1_715 e) ec12990_1786_1_113 ec12990_1786_1_289 ec12990_1786_1_219 ec12990_1786_1_247 (ec12990_1786_1_717 e ec12990_1786_1_48 ec12990_1786_1_113 (ec12990_1786_1_397 e) (ec12990_1786_1_963 e)) (ec12990_1786_1_720 e ec12990_1786_1_270 ec12990_1786_1_240 (nat_lit 64) (ec12990_1786_1_717 e ec12990_1786_1_87 ec12990_1786_1_270 (ec12990_1786_1_489 e) (ec12990_1786_1_711 e)))) (ec12990_1786_1_714 e (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_1786_1_1037 e)) (nat_lit 9) ((by decide +kernel)) (ec12990_1786_1_725 e ec12990_1786_1_518 ec12990_1786_1_449 Bool.true Bool.true (ec12990_1786_1_725 e ec12990_1786_1_261 ec12990_1786_1_384 Bool.false Bool.true (ec12990_1786_1_719 e ec12990_1786_1_237 Bool.false (nat_lit 9) (ec12990_1786_1_724 e ec12990_1786_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_220 (nat_lit 0) (ec12990_1786_1_714 e ec12990_1786_1_48 ec12990_1786_1_113 (ec12990_1786_1_397 e) (ec12990_1786_1_963 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec12990_1786_1_715 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec12990_1786_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec12990_1786_1_719 e ec12990_1786_1_363 Bool.true (nat_lit 63) (ec12990_1786_1_723 e ec12990_1786_1_286 ec12990_1786_1_102 ec12990_1786_1_252 ec12990_1786_1_226 (ec12990_1786_1_721 e ec12990_1786_1_270 ec12990_1786_1_238 (nat_lit 10) (ec12990_1786_1_714 e ec12990_1786_1_87 ec12990_1786_1_270 (ec12990_1786_1_489 e) (ec12990_1786_1_711 e))) (ec12990_1786_1_720 e ec12990_1786_1_65 ec12990_1786_1_200 (nat_lit 7) (ec12990_1786_1_1036 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 (Nat.add ec12990_1786_1_169 ec12990_1786_1_130) ec12990_1786_1_286 ec12990_1786_1_102 (Nat.mul (nat_lit 10) ec12990_1786_1_147) (Nat.mul (nat_lit 7) ec12990_1786_1_94) (ec12990_1786_1_420 ec12990_1786_1_270 ec12990_1786_1_147 (nat_lit 10) (ec12990_1786_1_412 ec12990_1786_1_29 ec12990_1786_1_270 ec12990_1786_1_176 ec12990_1786_1_413)) (ec12990_1786_1_417 ec12990_1786_1_65 ec12990_1786_1_94 (nat_lit 7) (ec12990_1786_1_414 (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_1786_1_773)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec12990_1786_1_411 ec12990_1786_1_280 ec12990_1786_1_103 ec12990_1786_1_169 ec12990_1786_1_130 (ec12990_1786_1_417 ec12990_1786_1_270 ec12990_1786_1_150 (nat_lit 100) (ec12990_1786_1_414 ec12990_1786_1_29 ec12990_1786_1_270 ec12990_1786_1_176 ec12990_1786_1_413)) (ec12990_1786_1_420 ec12990_1786_1_65 ec12990_1786_1_91 (nat_lit 70) (ec12990_1786_1_412 (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_1786_1_773)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec12990_1786_1_725 e ec12990_1786_1_328 ec12990_1786_1_244 Bool.false Bool.true (ec12990_1786_1_719 e ec12990_1786_1_311 Bool.false (nat_lit 9) (ec12990_1786_1_724 e ec12990_1786_1_101 (ec12990_1786_1_303 e) ec12990_1786_1_218 ec12990_1786_1_162 (ec12990_1786_1_721 e ec12990_1786_1_65 ec12990_1786_1_202 (nat_lit 100000) (ec12990_1786_1_714 e ec12990_1786_1_30 ec12990_1786_1_65 (ec12990_1786_1_332 e) (ec12990_1786_1_1009 e))) (ec12990_1786_1_717 e (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_1786_1_1037 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) (Nat.add ec12990_1786_1_331 ec12990_1786_1_296) ec12990_1786_1_101 (ec12990_1786_1_303 e) (Nat.mul (nat_lit 100000) ec12990_1786_1_173) (ec12990_1786_1_106 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_1786_1_570 e) ec12990_1786_1_65 ec12990_1786_1_173 (nat_lit 100000) (ec12990_1786_1_557 e ec12990_1786_1_20 ec12990_1786_1_65 (ec12990_1786_1_333 e) (ec12990_1786_1_892 e))) (ec12990_1786_1_558 e (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_1786_1_967 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1786_1_570 e) ec12990_1786_1_331 ec12990_1786_1_296 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_1786_1_570 e) ec12990_1786_1_313 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1786_1_570 e) ec12990_1786_1_115 (ec12990_1786_1_122 e) ec12990_1786_1_203 ec12990_1786_1_193 (ec12990_1786_1_573 e ec12990_1786_1_65 ec12990_1786_1_161 (nat_lit 100) (ec12990_1786_1_558 e ec12990_1786_1_20 ec12990_1786_1_65 (ec12990_1786_1_333 e) (ec12990_1786_1_892 e))) (ec12990_1786_1_557 e ec12990_1786_1_45 (ec12990_1786_1_122 e) (ec12990_1786_1_391 e) (ec12990_1786_1_561 e)) (ec12990_1786_1_134 ec12990_1786_1_274 (ec12990_1786_1_122 e) (ec12990_1786_1_134 ec12990_1786_1_251 ec12990_1786_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_1786_1_251 ec12990_1786_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec12990_1786_1_251 ec12990_1786_1_65 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_1786_1_274 ec12990_1786_1_251 ec12990_1786_1_258.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_1786_1_263 (ec12990_1786_1_72 e) (ec12990_1786_1_32 e ec_h0) ec12990_1786_1_264)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1786_1_570 e) (ec12990_1786_1_157 e) (ec12990_1786_1_303 e) ec12990_1786_1_225 ec12990_1786_1_146 (ec12990_1786_1_573 e (ec12990_1786_1_122 e) ec12990_1786_1_194 (nat_lit 1000) (ec12990_1786_1_558 e ec12990_1786_1_45 (ec12990_1786_1_122 e) (ec12990_1786_1_391 e) (ec12990_1786_1_561 e))) (ec12990_1786_1_557 e (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_1786_1_967 e)) (ec12990_1786_1_243 e)))))) (ec12990_1786_1_719 e ec12990_1786_1_216 Bool.true (nat_lit 999551) (ec12990_1786_1_723 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_1786_1_715 e)) (ec12990_1786_1_1036 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec12990_1786_1_1221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_703 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_733 ec12990_1786_1_703) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_733 ec12990_1786_1_703 Bool.false Bool.false (ec12990_1786_1_1203 e)

private theorem ec12990_1786_1_1223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_378 ec12990_1786_1_468) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1050 e (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) ec12990_1786_1_378 ec12990_1786_1_468 (ec12990_1786_1_1047 e ec12990_1786_1_142 (ec12990_1786_1_306 e) (ec12990_1786_1_671 e) (ec12990_1786_1_1186 e)) (ec12990_1786_1_1048 e ec12990_1786_1_299 (ec12990_1786_1_112 e) (ec12990_1786_1_1031 e) (ec12990_1786_1_1043 e))

private theorem ec12990_1786_1_1224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_1786_1_281 e) ec12990_1786_1_121 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_1786_1_281 e) ec12990_1786_1_121) (ec12990_1786_1_303 e) ec12990_1786_1_347 (ec12990_1786_1_43 (nat_lit 64) (ec12990_1786_1_281 e) ec12990_1786_1_65 ((ec12990_1786_1_230 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_263 (ec12990_1786_1_72 e) ec12990_1786_1_264 (ec12990_1786_1_32 e ec_h0)))) (ec12990_1786_1_1220 e ec_h0)

private theorem ec12990_1786_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec12990_1786_1_281 e) ec12990_1786_1_121 (ec12990_1786_1_1224 e ec_h0)

private theorem ec12990_1786_1_1226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_378 ec12990_1786_1_468) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1223 e (ec12990_1786_1_526 e ec_h0)

private theorem ec12990_1786_1_1227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_314 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1047 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894855680)) (ec12990_1786_1_1209 e)

private theorem ec12990_1786_1_1228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) ec12990_1786_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1048 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894855680)) (ec12990_1786_1_1209 e)

private theorem ec12990_1786_1_1229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_303 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_344) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1049 e (ec12990_1786_1_303 e) ec12990_1786_1_344 (nat_lit 65536) (ec12990_1786_1_1210 e)

private theorem ec12990_1786_1_1230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (ec12990_1786_1_303 e) ec12990_1786_1_339 → @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_367 ec12990_1786_1_339) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1051 e (ec12990_1786_1_157 e) (ec12990_1786_1_303 e) ec12990_1786_1_367 ec12990_1786_1_339 (ec12990_1786_1_1212 e)

private theorem ec12990_1786_1_1232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec12990_1786_1_116 (ec12990_1786_1_484 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) (Nat.add ec12990_1786_1_325 ec12990_1786_1_637) ec12990_1786_1_116 (ec12990_1786_1_484 e) (Nat.mul (nat_lit 5) ec12990_1786_1_164) (ec12990_1786_1_158 ec12990_1786_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_1786_1_820 e) ec12990_1786_1_65 ec12990_1786_1_164 (nat_lit 5) (ec12990_1786_1_821 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec12990_1786_1_1080 e))) (ec12990_1786_1_819 e ec12990_1786_1_0 (ec12990_1786_1_484 e) ec12990_1786_1_180 (ec12990_1786_1_1065 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec12990_1786_1_826 e ec12990_1786_1_325 ec12990_1786_1_637 Bool.false Bool.false (ec12990_1786_1_825 e ec12990_1786_1_118 (ec12990_1786_1_323 e) ec12990_1786_1_205 ec12990_1786_1_215 (ec12990_1786_1_860 e (nat_lit 2) (ec12990_1786_1_1091 e)) (ec12990_1786_1_821 e ec12990_1786_1_63 (ec12990_1786_1_323 e) (ec12990_1786_1_602 e) (ec12990_1786_1_1005 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) (Nat.add ec12990_1786_1_307 ec12990_1786_1_315) ec12990_1786_1_118 (ec12990_1786_1_323 e) (Nat.mul (nat_lit 2) ec12990_1786_1_135) (ec12990_1786_1_119 ec12990_1786_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_1786_1_554 e) ec12990_1786_1_65 ec12990_1786_1_135 (nat_lit 2) (ec12990_1786_1_556 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_1786_1_966 e))) (ec12990_1786_1_548 e ec12990_1786_1_26 (ec12990_1786_1_323 e) ec12990_1786_1_171 (ec12990_1786_1_888 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_1786_1_554 e) ec12990_1786_1_307 ec12990_1786_1_315 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_1786_1_554 e) ec12990_1786_1_279 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_1786_1_554 e) ec12990_1786_1_65 (ec12990_1786_1_28 e) ec12990_1786_1_128 ec12990_1786_1_210 (ec12990_1786_1_548 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_1786_1_966 e)) (ec12990_1786_1_556 e ec12990_1786_1_41 (ec12990_1786_1_28 e) (ec12990_1786_1_422 e) (ec12990_1786_1_549 e)) (ec12990_1786_1_39 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1786_1_554 e) (ec12990_1786_1_60 e) (ec12990_1786_1_323 e) ec12990_1786_1_223 ec12990_1786_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_1786_1_554 e) (ec12990_1786_1_28 e) ec12990_1786_1_192 (nat_lit 2) (ec12990_1786_1_548 e ec12990_1786_1_41 (ec12990_1786_1_28 e) (ec12990_1786_1_422 e) (ec12990_1786_1_549 e))) (ec12990_1786_1_556 e ec12990_1786_1_26 (ec12990_1786_1_323 e) ec12990_1786_1_171 (ec12990_1786_1_888 e)) (ec12990_1786_1_552 e))))) (ec12990_1786_1_826 e ec12990_1786_1_342 ec12990_1786_1_431 Bool.false Bool.false (ec12990_1786_1_825 e ec12990_1786_1_109 ec12990_1786_1_254 ec12990_1786_1_198 ec12990_1786_1_241 (ec12990_1786_1_860 e (nat_lit 3) (ec12990_1786_1_1091 e)) (ec12990_1786_1_821 e ec12990_1786_1_80 ec12990_1786_1_254 (ec12990_1786_1_743 e) (ec12990_1786_1_823 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_1786_1_254 ec12990_1786_1_109 ec12990_1786_1_343)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_1786_1_820 e) (ec12990_1786_1_453 e) (ec12990_1786_1_484 e) ec12990_1786_1_354 ec12990_1786_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_1786_1_820 e) (ec12990_1786_1_323 e) ec12990_1786_1_254 ec12990_1786_1_214 ec12990_1786_1_239 (ec12990_1786_1_819 e ec12990_1786_1_63 (ec12990_1786_1_323 e) (ec12990_1786_1_602 e) (ec12990_1786_1_1005 e)) (ec12990_1786_1_819 e ec12990_1786_1_80 ec12990_1786_1_254 (ec12990_1786_1_743 e) (ec12990_1786_1_823 e))) (ec12990_1786_1_821 e ec12990_1786_1_0 (ec12990_1786_1_484 e) ec12990_1786_1_180 (ec12990_1786_1_1065 e)) (ec12990_1786_1_452 e))))

private theorem ec12990_1786_1_1233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1786_1_65) (Nat.mul (nat_lit 70) ec12990_1786_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1059 e (nat_lit 70) (ec12990_1786_1_1228 e)

private theorem ec12990_1786_1_1234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_1786_1_65)) (Nat.mul (nat_lit 18446744073709551616) ec12990_1786_1_324) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1049 e ec12990_1786_1_65 ec12990_1786_1_324 (nat_lit 18446744073709551616) (ec12990_1786_1_1227 e)

private theorem ec12990_1786_1_1235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1786_1_65) (Nat.mul (nat_lit 1048576) ec12990_1786_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1059 e (nat_lit 1048576) (ec12990_1786_1_1228 e)

private theorem ec12990_1786_1_1236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 655359999)) ec12990_1786_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1053 e ec12990_1786_1_688 Bool.false (nat_lit 655359999) (ec12990_1786_1_1226 e ec_h0)

private theorem ec12990_1786_1_1237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (ec12990_1786_1_349 e) ec12990_1786_1_598 → @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_357 ec12990_1786_1_598) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) ec12990_1786_1_357 ec12990_1786_1_598 (ec12990_1786_1_1229 e)

private theorem ec12990_1786_1_1239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_705 e) ec12990_1786_1_877 → @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_658 ec12990_1786_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) ec12990_1786_1_658 ec12990_1786_1_877 (ec12990_1786_1_1213 e)

private theorem ec12990_1786_1_1240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add (nat_lit 0) ec12990_1786_1_322) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_1786_1_1045 e)) (ec12990_1786_1_1228 e)

private theorem ec12990_1786_1_1241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add (nat_lit 0) ec12990_1786_1_322) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1240 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec12990_1786_1_1243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (ec12990_1786_1_281 e) ec12990_1786_1_387 → @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_336 ec12990_1786_1_387) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e ec12990_1786_1_121 (ec12990_1786_1_281 e) ec12990_1786_1_336 ec12990_1786_1_387 (ec12990_1786_1_1234 e)

private theorem ec12990_1786_1_1250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_371 (ec12990_1786_1_647 e) (ec12990_1786_1_1072 e) (ec12990_1786_1_1215 e)

private theorem ec12990_1786_1_1251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_371 (ec12990_1786_1_1072 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_371 (ec12990_1786_1_647 e) (ec12990_1786_1_1072 e) (ec12990_1786_1_1215 e)

private theorem ec12990_1786_1_1252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_371 (ec12990_1786_1_647 e) (ec12990_1786_1_1072 e) (ec12990_1786_1_1215 e)

private theorem ec12990_1786_1_1253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_410 ec12990_1786_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_1786_1_1045 e) (ec12990_1786_1_297 e) (ec12990_1786_1_47 e) ec12990_1786_1_410 ec12990_1786_1_421 (ec12990_1786_1_1047 e ec12990_1786_1_217 (ec12990_1786_1_297 e) (ec12990_1786_1_917 e) (ec12990_1786_1_1178 e)) (ec12990_1786_1_1047 e ec12990_1786_1_232 (ec12990_1786_1_47 e) (ec12990_1786_1_942 e) (ec12990_1786_1_1177 e))

private theorem ec12990_1786_1_1254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_395 ec12990_1786_1_428) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) ec12990_1786_1_395 ec12990_1786_1_428 (ec12990_1786_1_1047 e ec12990_1786_1_195 (ec12990_1786_1_364 e) (ec12990_1786_1_849 e) (ec12990_1786_1_1181 e)) (ec12990_1786_1_1048 e ec12990_1786_1_245 (ec12990_1786_1_722 e) (ec12990_1786_1_959 e) (ec12990_1786_1_1175 e))

private theorem ec12990_1786_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 12089258177699547673213534207)) ec12990_1786_1_337) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_337 Bool.true (nat_lit 12089258177699547673213534207) (ec12990_1786_1_1241 e)

private theorem ec12990_1786_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_426 ec12990_1786_1_730) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec12990_1786_1_1045 e) (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) ec12990_1786_1_426 ec12990_1786_1_730 (ec12990_1786_1_1047 e ec12990_1786_1_245 (ec12990_1786_1_722 e) (ec12990_1786_1_959 e) (ec12990_1786_1_1175 e)) (ec12990_1786_1_1054 e (ec12990_1786_1_155 e) (ec12990_1786_1_653 e) ec12990_1786_1_446 ec12990_1786_1_463 (ec12990_1786_1_1048 e ec12990_1786_1_268 (ec12990_1786_1_155 e) (ec12990_1786_1_1001 e) (ec12990_1786_1_1170 e)) (ec12990_1786_1_1048 e ec12990_1786_1_290 (ec12990_1786_1_653 e) (ec12990_1786_1_1007 e) (ec12990_1786_1_1165 e)))

private theorem ec12990_1786_1_1258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (ec12990_1786_1_364 e) ec12990_1786_1_393 → @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_682 ec12990_1786_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1051 e (ec12990_1786_1_341 e) (ec12990_1786_1_364 e) ec12990_1786_1_682 ec12990_1786_1_393 (ec12990_1786_1_1253 e)

private theorem ec12990_1786_1_1259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_361 ec12990_1786_1_644) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_361 ec12990_1786_1_644 Bool.true Bool.false (ec12990_1786_1_1255 e)

private theorem ec12990_1786_1_1267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_775 e) ec12990_1786_1_776 → @Eq Real (ec12990_1786_1_647 e) (ec12990_1786_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_649 ec12990_1786_1_776) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_647 e) (ec12990_1786_1_775 e) ec12990_1786_1_649 ec12990_1786_1_776 (ec12990_1786_1_1252 e)

private theorem ec12990_1786_1_1268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_443 ec12990_1786_1_356) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1050 e (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) ec12990_1786_1_443 ec12990_1786_1_356 (ec12990_1786_1_1047 e ec12990_1786_1_268 (ec12990_1786_1_155 e) (ec12990_1786_1_1001 e) (ec12990_1786_1_1170 e)) (ec12990_1786_1_1195 e)

private theorem ec12990_1786_1_1269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_443 ec12990_1786_1_356) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1268 e (ec12990_1786_1_718 e ec_h0)

private theorem ec12990_1786_1_1270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec12990_1786_1_255 e) ec12990_1786_1_116 (ec12990_1786_1_484 e) (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec12990_1786_1_255 e) (nat_lit 5) ec12990_1786_1_65 (ec12990_1786_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec12990_1786_1_350 e) (ec12990_1786_1_255 e) (ec12990_1786_1_350 e) (ec12990_1786_1_259 e ec12990_1786_1_65 (ec12990_1786_1_350 e) ec12990_1786_1_65 (ec12990_1786_1_350 e) (ec12990_1786_1_262 e) ec12990_1786_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec12990_1786_1_350 e))) (ec12990_1786_1_262 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec12990_1786_1_647 e)) (ec12990_1786_1_1168 e) (ec12990_1786_1_1232 e ec_h0)

private theorem ec12990_1786_1_1274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_358 (ec12990_1786_1_47 e) (ec12990_1786_1_1068 e) (ec12990_1786_1_1251 e)

private theorem ec12990_1786_1_1275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_47 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_358 (ec12990_1786_1_47 e) (ec12990_1786_1_1068 e) (ec12990_1786_1_1251 e)

private theorem ec12990_1786_1_1276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_358 (ec12990_1786_1_1068 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_358 (ec12990_1786_1_47 e) (ec12990_1786_1_1068 e) (ec12990_1786_1_1251 e)

private theorem ec12990_1786_1_1277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_654) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1053 e ec12990_1786_1_654 Bool.false (nat_lit 65535999) (ec12990_1786_1_1269 e ec_h0)

private theorem ec12990_1786_1_1281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_668 ec12990_1786_1_796) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1052 e ec12990_1786_1_668 ec12990_1786_1_796 Bool.false Bool.false (ec12990_1786_1_1277 e ec_h0)

private theorem ec12990_1786_1_1282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) (ec12990_1786_1_653 e)) (Nat.add ec12990_1786_1_667 ec12990_1786_1_678) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1194 e (ec12990_1786_1_1120 e ec12990_1786_1_400 (ec12990_1786_1_653 e) (ec12990_1786_1_1093 e) (ec12990_1786_1_1174 e))

private theorem ec12990_1786_1_1284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_47 e) ec12990_1786_1_287) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1054 e (ec12990_1786_1_47 e) ec12990_1786_1_287 ec12990_1786_1_416 ec12990_1786_1_382 (ec12990_1786_1_1048 e ec12990_1786_1_232 (ec12990_1786_1_47 e) (ec12990_1786_1_942 e) (ec12990_1786_1_1177 e)) (ec12990_1786_1_1199 e)

private theorem ec12990_1786_1_1291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_297 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_338 (ec12990_1786_1_297 e) (ec12990_1786_1_1063 e) (ec12990_1786_1_1276 e)

private theorem ec12990_1786_1_1292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_338 (ec12990_1786_1_1063 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_338 (ec12990_1786_1_297 e) (ec12990_1786_1_1063 e) (ec12990_1786_1_1276 e)

private theorem ec12990_1786_1_1293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_297 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_338 (ec12990_1786_1_297 e) (ec12990_1786_1_1063 e) (ec12990_1786_1_1276 e)

private theorem ec12990_1786_1_1294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_388 ec12990_1786_1_381) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1051 e (ec12990_1786_1_281 e) (ec12990_1786_1_306 e) ec12990_1786_1_388 ec12990_1786_1_381 (ec12990_1786_1_1047 e ec12990_1786_1_178 (ec12990_1786_1_281 e) (ec12990_1786_1_771 e) (ec12990_1786_1_1182 e)) (ec12990_1786_1_1048 e ec12990_1786_1_142 (ec12990_1786_1_306 e) (ec12990_1786_1_671 e) (ec12990_1786_1_1186 e))

private theorem ec12990_1786_1_1295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_388 ec12990_1786_1_381) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1294 e (ec12990_1786_1_294 e)

private theorem ec12990_1786_1_1296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e))) (Nat.mul (nat_lit 2) ec12990_1786_1_577) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (Nat.add (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec12990_1786_1_577) ec12990_1786_1_651)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) s → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) ec12990_1786_1_651 (Nat.mul (nat_lit 2) ec12990_1786_1_577) (ec12990_1786_1_1250 e)

private theorem ec12990_1786_1_1298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 655359999)) ec12990_1786_1_626) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_626 Bool.false (nat_lit 655359999) (ec12990_1786_1_1295 e)

private theorem ec12990_1786_1_1299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_47 e)) ec12990_1786_1_642 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_630 ec12990_1786_1_642) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_1786_1_1123 e) (ec12990_1786_1_297 e) (ec12990_1786_1_47 e) ec12990_1786_1_630 ec12990_1786_1_642 (ec12990_1786_1_1293 e)

private theorem ec12990_1786_1_1300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_653 e)) (ec12990_1786_1_317 ec12990_1786_1_290) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (Nat.add (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (Nat.mul (Nat.succ n) (Nat.add (ec12990_1786_1_317 ec12990_1786_1_290) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) Bool.true → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382) (ec12990_1786_1_317 ec12990_1786_1_290) (ec12990_1786_1_1284 e)

private theorem ec12990_1786_1_1305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_327 (ec12990_1786_1_1041 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_327 (ec12990_1786_1_364 e) (ec12990_1786_1_1041 e) (ec12990_1786_1_1292 e)

private theorem ec12990_1786_1_1306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_364 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_327 (ec12990_1786_1_364 e) (ec12990_1786_1_1041 e) (ec12990_1786_1_1292 e)

private theorem ec12990_1786_1_1307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_364 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_327 (ec12990_1786_1_364 e) (ec12990_1786_1_1041 e) (ec12990_1786_1_1292 e)

private theorem ec12990_1786_1_1312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_722 e) ec12990_1786_1_652 → @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_621 ec12990_1786_1_652) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) ec12990_1786_1_621 ec12990_1786_1_652 (ec12990_1786_1_1307 e)

private theorem ec12990_1786_1_1317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_309 (ec12990_1786_1_1032 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_309 (ec12990_1786_1_281 e) (ec12990_1786_1_1032 e) (ec12990_1786_1_1305 e)

private theorem ec12990_1786_1_1318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_309) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_309 (ec12990_1786_1_281 e) (ec12990_1786_1_1032 e) (ec12990_1786_1_1305 e)

private theorem ec12990_1786_1_1319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_281 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_309) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_309 (ec12990_1786_1_281 e) (ec12990_1786_1_1032 e) (ec12990_1786_1_1305 e)

private theorem ec12990_1786_1_1320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_387 ec12990_1786_1_340) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1054 e (ec12990_1786_1_281 e) ec12990_1786_1_104 ec12990_1786_1_387 ec12990_1786_1_340 (ec12990_1786_1_1187 e) (ec12990_1786_1_1235 e)

private theorem ec12990_1786_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_336 ec12990_1786_1_387) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1243 e (ec12990_1786_1_1187 e)

private theorem ec12990_1786_1_1322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_682 ec12990_1786_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1258 e (ec12990_1786_1_1048 e ec12990_1786_1_195 (ec12990_1786_1_364 e) (ec12990_1786_1_849 e) (ec12990_1786_1_1181 e))

private theorem ec12990_1786_1_1324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_682 ec12990_1786_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1322 e (ec12990_1786_1_844 e ec_h0)

private theorem ec12990_1786_1_1325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (Nat.add (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (Nat.mul (Nat.succ n) (Nat.add (ec12990_1786_1_317 ec12990_1786_1_290) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) Bool.true → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1300 e (ec12990_1786_1_1047 e ec12990_1786_1_290 (ec12990_1786_1_653 e) (ec12990_1786_1_1007 e) (ec12990_1786_1_1165 e))

private theorem ec12990_1786_1_1326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (Nat.add (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (Nat.mul (Nat.succ (nat_lit 65535999)) (Nat.add (ec12990_1786_1_317 ec12990_1786_1_290) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) Bool.true → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1325 e (nat_lit 65535999)

private theorem ec12990_1786_1_1327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) Bool.true → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1326 e ((by decide +kernel))

private theorem ec12990_1786_1_1332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_788) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1053 e ec12990_1786_1_788 Bool.false (nat_lit 65535999) (ec12990_1786_1_1324 e ec_h0)

private theorem ec12990_1786_1_1334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_104 ec12990_1786_1_444 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_608 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_281 e) ec12990_1786_1_104 ec12990_1786_1_608 ec12990_1786_1_444 (ec12990_1786_1_1318 e)

private theorem ec12990_1786_1_1335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_306 e) ec12990_1786_1_597 → @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_614 ec12990_1786_1_597) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e (ec12990_1786_1_281 e) (ec12990_1786_1_306 e) ec12990_1786_1_614 ec12990_1786_1_597 (ec12990_1786_1_1319 e)

private theorem ec12990_1786_1_1336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_367 ec12990_1786_1_339) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1230 e (ec12990_1786_1_1211 e)

private theorem ec12990_1786_1_1337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_367 ec12990_1786_1_339) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1336 e (ec12990_1786_1_243 e)

private theorem ec12990_1786_1_1342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_306 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_302) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_302 (ec12990_1786_1_306 e) (ec12990_1786_1_1020 e) (ec12990_1786_1_1317 e)

private theorem ec12990_1786_1_1343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_302) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_302 (ec12990_1786_1_306 e) (ec12990_1786_1_1020 e) (ec12990_1786_1_1317 e)

private theorem ec12990_1786_1_1344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_302 (ec12990_1786_1_1020 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_302 (ec12990_1786_1_306 e) (ec12990_1786_1_1020 e) (ec12990_1786_1_1317 e)

private theorem ec12990_1786_1_1350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_280 ec12990_1786_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_380 ec12990_1786_1_335) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1216 e (ec12990_1786_1_1233 e)

private theorem ec12990_1786_1_1351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_380 ec12990_1786_1_335) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1350 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec12990_1786_1_1352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec12990_1786_1_581) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_581 Bool.false (nat_lit 65535) (ec12990_1786_1_1337 e)

private theorem ec12990_1786_1_1354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_733 ec12990_1786_1_703) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1221 e (ec12990_1786_1_1236 e ec_h0)

private theorem ec12990_1786_1_1356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 1966079)) ec12990_1786_1_590) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_590 Bool.true (nat_lit 1966079) (ec12990_1786_1_1351 e)

private theorem ec12990_1786_1_1357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_297 e) (ec12990_1786_1_152 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_693 ec12990_1786_1_627) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e (ec12990_1786_1_152 e) (ec12990_1786_1_297 e) ec12990_1786_1_693 ec12990_1786_1_627 (ec12990_1786_1_1133 e (ec12990_1786_1_112 e) ec12990_1786_1_680 (nat_lit 10) (ec12990_1786_1_1121 e ec12990_1786_1_408 (ec12990_1786_1_112 e) (ec12990_1786_1_1099 e) (ec12990_1786_1_1119 e))) (ec12990_1786_1_1291 e)

private theorem ec12990_1786_1_1358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_693 ec12990_1786_1_627) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1357 e (ec12990_1786_1_242 e)

private theorem ec12990_1786_1_1360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_908 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_594 ec12990_1786_1_908) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_594 ec12990_1786_1_908 Bool.false Bool.false (ec12990_1786_1_1352 e)

private theorem ec12990_1786_1_1363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_112 e) ec12990_1786_1_684 → @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_596 ec12990_1786_1_684) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1129 e (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) ec12990_1786_1_596 ec12990_1786_1_684 (ec12990_1786_1_1342 e)

private theorem ec12990_1786_1_1368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_760 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_607 ec12990_1786_1_760) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_607 ec12990_1786_1_760 Bool.true Bool.true (ec12990_1786_1_1356 e)

private theorem ec12990_1786_1_1369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_28 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_284 (ec12990_1786_1_28 e) (ec12990_1786_1_1016 e) (ec12990_1786_1_1344 e)

private theorem ec12990_1786_1_1370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_28 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_284 (ec12990_1786_1_28 e) (ec12990_1786_1_1016 e) (ec12990_1786_1_1344 e)

private theorem ec12990_1786_1_1371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_284 (ec12990_1786_1_1016 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_284 (ec12990_1786_1_28 e) (ec12990_1786_1_1016 e) (ec12990_1786_1_1344 e)

private theorem ec12990_1786_1_1374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_868) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_868 Bool.false (nat_lit 65535999) (ec12990_1786_1_1358 e)

private theorem ec12990_1786_1_1378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec12990_1786_1_28 e))) (Nat.mul (nat_lit 8) ec12990_1786_1_586) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_28 e) ec12990_1786_1_586 (nat_lit 8) (ec12990_1786_1_1370 e)

private theorem ec12990_1786_1_1379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_28 e)) (Nat.mul (nat_lit 2) ec12990_1786_1_585) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1128 e (ec12990_1786_1_28 e) ec12990_1786_1_585 (nat_lit 2) (ec12990_1786_1_1369 e)

private theorem ec12990_1786_1_1386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_584 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_272) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_272 (ec12990_1786_1_584 e) (ec12990_1786_1_995 e) (ec12990_1786_1_1371 e)

private theorem ec12990_1786_1_1387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_584 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_272) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_272 (ec12990_1786_1_584 e) (ec12990_1786_1_995 e) (ec12990_1786_1_1371 e)

private theorem ec12990_1786_1_1388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_272 (ec12990_1786_1_995 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_272 (ec12990_1786_1_584 e) (ec12990_1786_1_995 e) (ec12990_1786_1_1371 e)

private theorem ec12990_1786_1_1389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_986 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_876 ec12990_1786_1_986) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_876 ec12990_1786_1_986 Bool.false Bool.false (ec12990_1786_1_1374 e)

private theorem ec12990_1786_1_1392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_647 e) ec12990_1786_1_651 → @LT.lt Real Real.instLT (ec12990_1786_1_52 e) (ec12990_1786_1_647 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_605 ec12990_1786_1_651) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (ec12990_1786_1_52 e) (ec12990_1786_1_647 e) ec12990_1786_1_605 ec12990_1786_1_651 (ec12990_1786_1_1378 e)

private theorem ec12990_1786_1_1394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e))) (Nat.mul (nat_lit 2) ec12990_1786_1_577) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_584 e) ec12990_1786_1_577 (nat_lit 2) (ec12990_1786_1_1387 e)

private theorem ec12990_1786_1_1395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_484 e) ec12990_1786_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_584 e) (ec12990_1786_1_484 e)) (Nat.add ec12990_1786_1_579 ec12990_1786_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_584 e) (ec12990_1786_1_484 e) ec12990_1786_1_579 ec12990_1786_1_511 (ec12990_1786_1_1386 e)

private theorem ec12990_1786_1_1399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_254) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_256 ec12990_1786_1_254 (ec12990_1786_1_985 e) (ec12990_1786_1_1388 e)

private theorem ec12990_1786_1_1400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_256 (ec12990_1786_1_985 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_256 ec12990_1786_1_254 (ec12990_1786_1_985 e) (ec12990_1786_1_1388 e)

private theorem ec12990_1786_1_1401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) ec12990_1786_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_256 ec12990_1786_1_254 (ec12990_1786_1_985 e) (ec12990_1786_1_1388 e)

private theorem ec12990_1786_1_1402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_596 ec12990_1786_1_684) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1363 e (ec12990_1786_1_1120 e ec12990_1786_1_408 (ec12990_1786_1_112 e) (ec12990_1786_1_1099 e) (ec12990_1786_1_1119 e))

private theorem ec12990_1786_1_1403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_596 ec12990_1786_1_684) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1402 e (ec12990_1786_1_526 e ec_h0)

private theorem ec12990_1786_1_1408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_658 ec12990_1786_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1239 e (ec12990_1786_1_1282 e)

private theorem ec12990_1786_1_1409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_109 ec12990_1786_1_442 → @Eq Real ec12990_1786_1_254 ec12990_1786_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_565 ec12990_1786_1_442) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e ec12990_1786_1_254 ec12990_1786_1_109 ec12990_1786_1_565 ec12990_1786_1_442 (ec12990_1786_1_1399 e)

private theorem ec12990_1786_1_1414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_234 (ec12990_1786_1_965 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_234 (ec12990_1786_1_323 e) (ec12990_1786_1_965 e) (ec12990_1786_1_1400 e)

private theorem ec12990_1786_1_1415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_323 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_234 (ec12990_1786_1_323 e) (ec12990_1786_1_965 e) (ec12990_1786_1_1400 e)

private theorem ec12990_1786_1_1416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_323 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_234 (ec12990_1786_1_323 e) (ec12990_1786_1_965 e) (ec12990_1786_1_1400 e)

private theorem ec12990_1786_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 655359999)) ec12990_1786_1_852) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_852 Bool.false (nat_lit 655359999) (ec12990_1786_1_1403 e ec_h0)

private theorem ec12990_1786_1_1425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_60 e) ec12990_1786_1_601 → @Eq Real (ec12990_1786_1_323 e) (ec12990_1786_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_541 ec12990_1786_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_323 e) (ec12990_1786_1_60 e) ec12990_1786_1_541 ec12990_1786_1_601 (ec12990_1786_1_1416 e)

private theorem ec12990_1786_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_254 ec12990_1786_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_323 e) ec12990_1786_1_254) (Nat.add ec12990_1786_1_540 ec12990_1786_1_569) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_323 e) ec12990_1786_1_254 ec12990_1786_1_540 ec12990_1786_1_569 (ec12990_1786_1_1415 e)

private theorem ec12990_1786_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_212 (ec12990_1786_1_913 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_212 (ec12990_1786_1_501 e) (ec12990_1786_1_913 e) (ec12990_1786_1_1414 e)

private theorem ec12990_1786_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_501 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_212 (ec12990_1786_1_501 e) (ec12990_1786_1_913 e) (ec12990_1786_1_1414 e)

private theorem ec12990_1786_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_501 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_212 (ec12990_1786_1_501 e) (ec12990_1786_1_913 e) (ec12990_1786_1_1414 e)

private theorem ec12990_1786_1_1433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_621 ec12990_1786_1_652) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1312 e (ec12990_1786_1_1214 e)

private theorem ec12990_1786_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_336 ec12990_1786_1_387) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1321 e (ec12990_1786_1_1225 e ec_h0)

private theorem ec12990_1786_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_501 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_532) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_501 e) ec12990_1786_1_532 (nat_lit 65536) (ec12990_1786_1_1428 e)

private theorem ec12990_1786_1_1436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_361 ec12990_1786_1_644) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1259 e (ec12990_1786_1_1298 e)

private theorem ec12990_1786_1_1439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_269 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_197) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_197 (ec12990_1786_1_269 e) (ec12990_1786_1_874 e) (ec12990_1786_1_1427 e)

private theorem ec12990_1786_1_1440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_269 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_197) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_197 (ec12990_1786_1_269 e) (ec12990_1786_1_874 e) (ec12990_1786_1_1427 e)

private theorem ec12990_1786_1_1441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_197 (ec12990_1786_1_874 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_197 (ec12990_1786_1_269 e) (ec12990_1786_1_874 e) (ec12990_1786_1_1427 e)

private theorem ec12990_1786_1_1448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 655359998)) ec12990_1786_1_604) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1053 e ec12990_1786_1_604 Bool.true (nat_lit 655359998) (ec12990_1786_1_1434 e ec_h0)

private theorem ec12990_1786_1_1449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_357 ec12990_1786_1_598) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1237 e (ec12990_1786_1_1320 e)

private theorem ec12990_1786_1_1453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_357 ec12990_1786_1_598) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1449 e (ec12990_1786_1_390 e)

private theorem ec12990_1786_1_1454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_630 ec12990_1786_1_642) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1299 e (ec12990_1786_1_1275 e)

private theorem ec12990_1786_1_1455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_269 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_520) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_269 e) ec12990_1786_1_520 (nat_lit 65536) (ec12990_1786_1_1439 e)

private theorem ec12990_1786_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_165 (ec12990_1786_1_484 e) (ec12990_1786_1_735 e) (ec12990_1786_1_1441 e)

private theorem ec12990_1786_1_1457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_484 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_165 (ec12990_1786_1_484 e) (ec12990_1786_1_735 e) (ec12990_1786_1_1441 e)

private theorem ec12990_1786_1_1458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_165 (ec12990_1786_1_735 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_165 (ec12990_1786_1_484 e) (ec12990_1786_1_735 e) (ec12990_1786_1_1441 e)

private theorem ec12990_1786_1_1459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_501 e) ec12990_1786_1_531 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_269 e) (ec12990_1786_1_501 e)) (Nat.add ec12990_1786_1_519 ec12990_1786_1_531) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_269 e) (ec12990_1786_1_501 e) ec12990_1786_1_519 ec12990_1786_1_531 (ec12990_1786_1_1440 e)

private theorem ec12990_1786_1_1460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_550 e) ec12990_1786_1_746 → @LT.lt Real Real.instLT (ec12990_1786_1_521 e) (ec12990_1786_1_550 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_547 ec12990_1786_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (ec12990_1786_1_521 e) (ec12990_1786_1_550 e) ec12990_1786_1_547 ec12990_1786_1_746 (ec12990_1786_1_1435 e)

private theorem ec12990_1786_1_1466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_927 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_740 ec12990_1786_1_927) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_740 ec12990_1786_1_927 Bool.true Bool.false (ec12990_1786_1_1453 e)

private theorem ec12990_1786_1_1469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_364 e) ec12990_1786_1_616 → @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_846 ec12990_1786_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e (ec12990_1786_1_341 e) (ec12990_1786_1_364 e) ec12990_1786_1_846 ec12990_1786_1_616 (ec12990_1786_1_1454 e)

private theorem ec12990_1786_1_1471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_138 (ec12990_1786_1_610 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_138 (ec12990_1786_1_255 e) (ec12990_1786_1_610 e) (ec12990_1786_1_1458 e)

private theorem ec12990_1786_1_1472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_138 (ec12990_1786_1_255 e) (ec12990_1786_1_610 e) (ec12990_1786_1_1458 e)

private theorem ec12990_1786_1_1473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_138 (ec12990_1786_1_255 e) (ec12990_1786_1_610 e) (ec12990_1786_1_1458 e)

private theorem ec12990_1786_1_1474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) ec12990_1786_1_738 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_269 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_537 ec12990_1786_1_738) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_269 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) ec12990_1786_1_537 ec12990_1786_1_738 (ec12990_1786_1_1455 e)

private theorem ec12990_1786_1_1475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_104 ec12990_1786_1_444 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_484 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_511 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_484 e) ec12990_1786_1_104 ec12990_1786_1_511 ec12990_1786_1_444 (ec12990_1786_1_1456 e)

private theorem ec12990_1786_1_1476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_453 e) ec12990_1786_1_782 → @Eq Real (ec12990_1786_1_484 e) (ec12990_1786_1_453 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_499 ec12990_1786_1_782) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_484 e) (ec12990_1786_1_453 e) ec12990_1786_1_499 ec12990_1786_1_782 (ec12990_1786_1_1457 e)

private theorem ec12990_1786_1_1488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_82 ec12990_1786_1_113 (ec12990_1786_1_493 e) (ec12990_1786_1_1471 e)

private theorem ec12990_1786_1_1489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) ec12990_1786_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_82 ec12990_1786_1_113 (ec12990_1786_1_493 e) (ec12990_1786_1_1471 e)

private theorem ec12990_1786_1_1490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_82 (ec12990_1786_1_493 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_82 ec12990_1786_1_113 (ec12990_1786_1_493 e) (ec12990_1786_1_1471 e)

private theorem ec12990_1786_1_1491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec12990_1786_1_255 e))) (Nat.mul (nat_lit 5) ec12990_1786_1_482) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_255 e) ec12990_1786_1_482 (nat_lit 5) (ec12990_1786_1_1472 e)

private theorem ec12990_1786_1_1492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_104 ec12990_1786_1_444 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_481 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_255 e) ec12990_1786_1_104 ec12990_1786_1_481 ec12990_1786_1_444 (ec12990_1786_1_1473 e)

private theorem ec12990_1786_1_1502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_46 (ec12990_1786_1_122 e) (ec12990_1786_1_399 e) (ec12990_1786_1_1490 e)

private theorem ec12990_1786_1_1503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_46 (ec12990_1786_1_399 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_46 (ec12990_1786_1_122 e) (ec12990_1786_1_399 e) (ec12990_1786_1_1490 e)

private theorem ec12990_1786_1_1504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_122 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_46 (ec12990_1786_1_122 e) (ec12990_1786_1_399 e) (ec12990_1786_1_1490 e)

private theorem ec12990_1786_1_1505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_47 e) ec12990_1786_1_641 → @LE.le Real Real.instLE ec12990_1786_1_113 (ec12990_1786_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_471 ec12990_1786_1_641) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1129 e ec12990_1786_1_113 (ec12990_1786_1_47 e) ec12990_1786_1_471 ec12990_1786_1_641 (ec12990_1786_1_1488 e)

private theorem ec12990_1786_1_1506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_647 e) ec12990_1786_1_651 → @LE.le Real Real.instLE (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_506 ec12990_1786_1_651) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1129 e (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) ec12990_1786_1_506 ec12990_1786_1_651 (ec12990_1786_1_1491 e)

private theorem ec12990_1786_1_1512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_668 ec12990_1786_1_796) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1281 e ec_h0 (ec12990_1786_1_1332 e ec_h0)

private theorem ec12990_1786_1_1516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add (nat_lit 0) ec12990_1786_1_473) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_113 (nat_lit 0) ec12990_1786_1_473 (ec12990_1786_1_1124 e) (ec12990_1786_1_1489 e)

private theorem ec12990_1786_1_1517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add (nat_lit 0) ec12990_1786_1_473) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1516 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec12990_1786_1_1518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_24 ec12990_1786_1_183 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_24 (ec12990_1786_1_303 e) ec12990_1786_1_183 (ec12990_1786_1_1503 e)

private theorem ec12990_1786_1_1519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_303 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_24 (ec12990_1786_1_303 e) ec12990_1786_1_183 (ec12990_1786_1_1503 e)

private theorem ec12990_1786_1_1520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_303 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_24 (ec12990_1786_1_303 e) ec12990_1786_1_183 (ec12990_1786_1_1503 e)

private theorem ec12990_1786_1_1521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1786_1_122 e))) (Nat.mul (nat_lit 1000) ec12990_1786_1_464) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_122 e) ec12990_1786_1_464 (nat_lit 1000) (ec12990_1786_1_1504 e)

private theorem ec12990_1786_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_52 e) (ec12990_1786_1_647 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_605 ec12990_1786_1_651) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1392 e (ec12990_1786_1_1250 e)

private theorem ec12990_1786_1_1537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894930080)) (ec12990_1786_1_1518 e)

private theorem ec12990_1786_1_1538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) ec12990_1786_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894930080)) (ec12990_1786_1_1518 e)

private theorem ec12990_1786_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_478) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_478 Bool.false (nat_lit 65535999) (ec12990_1786_1_1517 e)

private theorem ec12990_1786_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_303 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_445) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_303 e) ec12990_1786_1_445 (nat_lit 65536) (ec12990_1786_1_1519 e)

private theorem ec12990_1786_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_303 e) ec12990_1786_1_437 → @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_472 ec12990_1786_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e (ec12990_1786_1_157 e) (ec12990_1786_1_303 e) ec12990_1786_1_472 ec12990_1786_1_437 (ec12990_1786_1_1521 e)

private theorem ec12990_1786_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1786_1_65) (Nat.mul (nat_lit 3) ec12990_1786_1_432) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1137 e (nat_lit 3) (ec12990_1786_1_1538 e)

private theorem ec12990_1786_1_1551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_1786_1_65)) (Nat.mul (nat_lit 18446744073709551616) ec12990_1786_1_425) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e ec12990_1786_1_65 ec12990_1786_1_425 (nat_lit 18446744073709551616) (ec12990_1786_1_1537 e)

private theorem ec12990_1786_1_1552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1786_1_65) (Nat.mul (nat_lit 1048576) ec12990_1786_1_432) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1137 e (nat_lit 1048576) (ec12990_1786_1_1538 e)

private theorem ec12990_1786_1_1556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_349 e) ec12990_1786_1_772 → @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_462 ec12990_1786_1_772) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) ec12990_1786_1_462 ec12990_1786_1_772 (ec12990_1786_1_1541 e)

private theorem ec12990_1786_1_1558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_516 ec12990_1786_1_949) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_516 ec12990_1786_1_949 Bool.false Bool.false (ec12990_1786_1_1539 e)

private theorem ec12990_1786_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add (nat_lit 0) ec12990_1786_1_432) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_432 (ec12990_1786_1_1124 e) (ec12990_1786_1_1538 e)

private theorem ec12990_1786_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add (nat_lit 0) ec12990_1786_1_432) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1565 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec12990_1786_1_1567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_281 e) ec12990_1786_1_608 → @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_441 ec12990_1786_1_608) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e ec12990_1786_1_121 (ec12990_1786_1_281 e) ec12990_1786_1_441 ec12990_1786_1_608 (ec12990_1786_1_1551 e)

private theorem ec12990_1786_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 12089258177699547671253999407)) ec12990_1786_1_438) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_438 Bool.true (nat_lit 12089258177699547671253999407) (ec12990_1786_1_1566 e)

private theorem ec12990_1786_1_1583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_614 ec12990_1786_1_597) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1335 e (ec12990_1786_1_1343 e)

private theorem ec12990_1786_1_1584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_614 ec12990_1786_1_597) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1583 e (ec12990_1786_1_294 e)

private theorem ec12990_1786_1_1585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (Nat.add (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec12990_1786_1_577) ec12990_1786_1_651)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) s → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1296 e (ec12990_1786_1_1394 e)

private theorem ec12990_1786_1_1586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (Nat.add (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (Nat.mul (Nat.succ (nat_lit 899)) (Nat.add (Nat.mul (nat_lit 2) ec12990_1786_1_577) ec12990_1786_1_651)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) s → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1585 e (nat_lit 899)

private theorem ec12990_1786_1_1587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) s → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1586 e ((by decide +kernel))

private theorem ec12990_1786_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) Bool.true → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1587 e Bool.true

private theorem ec12990_1786_1_1590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 655359999)) ec12990_1786_1_818) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_818 Bool.false (nat_lit 655359999) (ec12990_1786_1_1584 e)

private theorem ec12990_1786_1_1597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_594 ec12990_1786_1_908) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1360 e (ec12990_1786_1_1354 e ec_h0)

private theorem ec12990_1786_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_742 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_827 ec12990_1786_1_742) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_827 ec12990_1786_1_742 Bool.false Bool.false (ec12990_1786_1_1590 e)

private theorem ec12990_1786_1_1600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_664 ec12990_1786_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1192 e (ec12990_1786_1_1502 e)

private theorem ec12990_1786_1_1601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_664 ec12990_1786_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1600 e (ec12990_1786_1_718 e ec_h0)

private theorem ec12990_1786_1_1608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_806) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_806 Bool.false (nat_lit 65535999) (ec12990_1786_1_1601 e ec_h0)

private theorem ec12990_1786_1_1618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_467 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_812 ec12990_1786_1_467) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_812 ec12990_1786_1_467 Bool.false Bool.true (ec12990_1786_1_1608 e ec_h0)

private theorem ec12990_1786_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_506 ec12990_1786_1_651) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1506 e (ec12990_1786_1_1250 e)

private theorem ec12990_1786_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1786_1_113 (ec12990_1786_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_471 ec12990_1786_1_641) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1505 e (ec12990_1786_1_1274 e)

private theorem ec12990_1786_1_1628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_471 ec12990_1786_1_641) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1627 e (ec12990_1786_1_231 e ec_h0)

private theorem ec12990_1786_1_1630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_846 ec12990_1786_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1469 e (ec12990_1786_1_1306 e)

private theorem ec12990_1786_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_846 ec12990_1786_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1630 e (ec12990_1786_1_844 e ec_h0)

private theorem ec12990_1786_1_1632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_791) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_791 Bool.false (nat_lit 65535999) (ec12990_1786_1_1628 e ec_h0)

private theorem ec12990_1786_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_934) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_934 Bool.false (nat_lit 65535999) (ec12990_1786_1_1631 e ec_h0)

private theorem ec12990_1786_1_1641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_883 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_802 ec12990_1786_1_883) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_802 ec12990_1786_1_883 Bool.false Bool.true (ec12990_1786_1_1632 e ec_h0)

private theorem ec12990_1786_1_1646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_323 e) (ec12990_1786_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_541 ec12990_1786_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1425 e (ec12990_1786_1_1379 e)

private theorem ec12990_1786_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_541 ec12990_1786_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1646 e (ec12990_1786_1_552 e)

private theorem ec12990_1786_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_607 ec12990_1786_1_760) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1368 e (ec12990_1786_1_1436 e)

private theorem ec12990_1786_1_1650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_900 ec12990_1786_1_957) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_900 ec12990_1786_1_957 Bool.true Bool.false (ec12990_1786_1_1648 e)

private theorem ec12990_1786_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 2799)) ec12990_1786_1_798) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_798 Bool.false (nat_lit 2799) (ec12990_1786_1_1647 e)

private theorem ec12990_1786_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_323 e) ec12990_1786_1_254) (Nat.add ec12990_1786_1_540 ec12990_1786_1_569) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1426 e (ec12990_1786_1_1401 e)

private theorem ec12990_1786_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_584 e) (ec12990_1786_1_484 e)) (Nat.add ec12990_1786_1_579 ec12990_1786_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1395 e (ec12990_1786_1_1456 e)

private theorem ec12990_1786_1_1683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_608 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1334 e (ec12990_1786_1_1552 e)

private theorem ec12990_1786_1_1684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_441 ec12990_1786_1_608) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1567 e (ec12990_1786_1_1318 e)

private theorem ec12990_1786_1_1686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_269 e) (ec12990_1786_1_501 e)) (Nat.add ec12990_1786_1_519 ec12990_1786_1_531) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1459 e (ec12990_1786_1_1429 e)

private theorem ec12990_1786_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_506 ec12990_1786_1_651) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1619 e (ec12990_1786_1_1270 e ec_h0)

private theorem ec12990_1786_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 199)) ec12990_1786_1_810) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_810 Bool.false (nat_lit 199) (ec12990_1786_1_1693 e ec_h0)

private theorem ec12990_1786_1_1717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_254 ec12990_1786_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_565 ec12990_1786_1_442) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1409 e (ec12990_1786_1_1550 e)

private theorem ec12990_1786_1_1718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_565 ec12990_1786_1_442) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1717 e ec12990_1786_1_343

private theorem ec12990_1786_1_1723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 2799)) ec12990_1786_1_759) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_759 Bool.false (nat_lit 2799) (ec12990_1786_1_1718 e)

private theorem ec12990_1786_1_1724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_740 ec12990_1786_1_927) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1466 e (ec12990_1786_1_1512 e ec_h0)

private theorem ec12990_1786_1_1725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_653 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_269 e) (ec12990_1786_1_501 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_674 ec12990_1786_1_767) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_653 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_269 e) (ec12990_1786_1_501 e)) ec12990_1786_1_674 ec12990_1786_1_767 (ec12990_1786_1_1121 e ec12990_1786_1_400 (ec12990_1786_1_653 e) (ec12990_1786_1_1093 e) (ec12990_1786_1_1174 e)) (ec12990_1786_1_1686 e)

private theorem ec12990_1786_1_1727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_982 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_984 ec12990_1786_1_982) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1052 e ec12990_1786_1_984 ec12990_1786_1_982 Bool.true Bool.true (ec12990_1786_1_1724 e ec_h0)

private theorem ec12990_1786_1_1730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_997 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_762 ec12990_1786_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_762 ec12990_1786_1_997 Bool.false Bool.false (ec12990_1786_1_1723 e)

private theorem ec12990_1786_1_1732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_441 ec12990_1786_1_608) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1684 e (ec12990_1786_1_1225 e ec_h0)

private theorem ec12990_1786_1_1735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_647 e) (ec12990_1786_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_649 ec12990_1786_1_776) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1267 e (ec12990_1786_1_1667 e)

private theorem ec12990_1786_1_1738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 655359998)) ec12990_1786_1_774) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_774 Bool.true (nat_lit 655359998) (ec12990_1786_1_1732 e ec_h0)

private theorem ec12990_1786_1_1741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_484 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_511 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1475 e (ec12990_1786_1_1552 e)

private theorem ec12990_1786_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_481 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1492 e (ec12990_1786_1_1552 e)

private theorem ec12990_1786_1_1747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_972 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_777 ec12990_1786_1_972) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_777 ec12990_1786_1_972 Bool.true Bool.true (ec12990_1786_1_1738 e ec_h0)

private theorem ec12990_1786_1_1748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_649 ec12990_1786_1_776) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1735 e (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec12990_1786_1_484 e) (ec12990_1786_1_255 e) (ec12990_1786_1_206 e) (ec12990_1786_1_647 e) (ec12990_1786_1_775 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec12990_1786_1_539 e (ec12990_1786_1_255 e)) (ec12990_1786_1_647 e) (ec12990_1786_1_702 e) (ec12990_1786_1_494 e (ec12990_1786_1_255 e) (ec12990_1786_1_583 e) (ec12990_1786_1_350 e) (ec12990_1786_1_702 e) (ec12990_1786_1_492 e) (ec12990_1786_1_262 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec12990_1786_1_255 e) (ec12990_1786_1_583 e) ec12990_1786_1_65 (ec12990_1786_1_583 e) (ec12990_1786_1_588 e))) (ec12990_1786_1_259 e (ec12990_1786_1_484 e) (ec12990_1786_1_350 e) (ec12990_1786_1_583 e) (ec12990_1786_1_702 e) (ec12990_1786_1_262 e) (ec12990_1786_1_492 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec12990_1786_1_255 e) ec12990_1786_1_65 (ec12990_1786_1_583 e) (ec12990_1786_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec12990_1786_1_583 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec12990_1786_1_484 e) (ec12990_1786_1_71 e) ec12990_1786_1_65 (ec12990_1786_1_584 e) (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec12990_1786_1_584 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec12990_1786_1_583 e) (ec12990_1786_1_484 e) (ec12990_1786_1_583 e) (ec12990_1786_1_494 e ec12990_1786_1_65 (ec12990_1786_1_583 e) ec12990_1786_1_65 (ec12990_1786_1_583 e) (ec12990_1786_1_492 e) ec12990_1786_1_81 (ec12990_1786_1_588 e)) (ec12990_1786_1_492 e))) (ec12990_1786_1_204 e))

private theorem ec12990_1786_1_1753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_472 ec12990_1786_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1543 e (ec12990_1786_1_1520 e)

private theorem ec12990_1786_1_1755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_472 ec12990_1786_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1753 e (ec12990_1786_1_243 e)

private theorem ec12990_1786_1_1757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 1799)) ec12990_1786_1_914) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_914 Bool.false (nat_lit 1799) (ec12990_1786_1_1748 e)

private theorem ec12990_1786_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec12990_1786_1_737) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_737 Bool.false (nat_lit 65535) (ec12990_1786_1_1755 e)

private theorem ec12990_1786_1_1762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_861 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_919 ec12990_1786_1_861) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_919 ec12990_1786_1_861 Bool.false Bool.false (ec12990_1786_1_1757 e)

private theorem ec12990_1786_1_1765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_674 ec12990_1786_1_767) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1725 e (ec12990_1786_1_1201 e ec_h0)

private theorem ec12990_1786_1_1770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_916) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_916 Bool.false (nat_lit 65535999) (ec12990_1786_1_1765 e ec_h0)

private theorem ec12990_1786_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_857 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_920 ec12990_1786_1_857) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_920 ec12990_1786_1_857 Bool.false Bool.true (ec12990_1786_1_1770 e ec_h0)

private theorem ec12990_1786_1_1794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_484 e) (ec12990_1786_1_453 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_499 ec12990_1786_1_782) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1476 e (ec12990_1786_1_1656 e)

private theorem ec12990_1786_1_1795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_499 ec12990_1786_1_782) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1794 e (ec12990_1786_1_452 e)

private theorem ec12990_1786_1_1798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_812 ec12990_1786_1_467) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1618 e ec_h0 (ec12990_1786_1_1576 e)

private theorem ec12990_1786_1_1801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 2799)) ec12990_1786_1_896) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_896 Bool.false (nat_lit 2799) (ec12990_1786_1_1795 e)

private theorem ec12990_1786_1_1802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_902 ec12990_1786_1_809) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_902 ec12990_1786_1_809 Bool.false Bool.false (ec12990_1786_1_1801 e)

private theorem ec12990_1786_1_1803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_979 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_905 ec12990_1786_1_979) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_905 ec12990_1786_1_979 Bool.true Bool.false (ec12990_1786_1_1798 e ec_h0)

private theorem ec12990_1786_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_900 ec12990_1786_1_957) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1650 e (ec12990_1786_1_1597 e ec_h0)

private theorem ec12990_1786_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_462 ec12990_1786_1_772) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1556 e (ec12990_1786_1_1683 e)

private theorem ec12990_1786_1_1822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_462 ec12990_1786_1_772) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1821 e (ec12990_1786_1_390 e)

private theorem ec12990_1786_1_1824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_1061 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1052 e ec12990_1786_1_1015 ec12990_1786_1_1061 Bool.true Bool.true (ec12990_1786_1_1819 e ec_h0)

private theorem ec12990_1786_1_1828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_521 e) (ec12990_1786_1_550 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_547 ec12990_1786_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1460 e (ec12990_1786_1_1741 e)

private theorem ec12990_1786_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_919 ec12990_1786_1_861) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1762 e (ec12990_1786_1_1417 e ec_h0)

private theorem ec12990_1786_1_1830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_269 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_537 ec12990_1786_1_738) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1474 e (ec12990_1786_1_1746 e)

private theorem ec12990_1786_1_1831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_537 ec12990_1786_1_738) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1830 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec12990_1786_1_255 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_255 e) (ec12990_1786_1_1168 e)))

private theorem ec12990_1786_1_1832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 999)) ec12990_1786_1_865) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_865 Bool.true (nat_lit 999) (ec12990_1786_1_1831 e)

private theorem ec12990_1786_1_1835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_547 ec12990_1786_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1828 e (ec12990_1786_1_1185 e ec_h0)

private theorem ec12990_1786_1_1839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1004 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_870 ec12990_1786_1_1004) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_870 ec12990_1786_1_1004 Bool.true Bool.true (ec12990_1786_1_1832 e)

private theorem ec12990_1786_1_1843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 999)) ec12990_1786_1_873) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_873 Bool.true (nat_lit 999) (ec12990_1786_1_1835 e ec_h0)

private theorem ec12990_1786_1_1847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_882 ec12990_1786_1_936) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_882 ec12990_1786_1_936 Bool.true Bool.false (ec12990_1786_1_1843 e ec_h0)

private theorem ec12990_1786_1_1853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_827 ec12990_1786_1_742) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1599 e (ec12990_1786_1_1761 e)

private theorem ec12990_1786_1_1871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_902 ec12990_1786_1_809) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1802 e (ec12990_1786_1_1651 e)

private theorem ec12990_1786_1_1874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_802 ec12990_1786_1_883) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1641 e ec_h0 (ec12990_1786_1_1822 e)

private theorem ec12990_1786_1_1875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1040 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_977 ec12990_1786_1_1040) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_977 ec12990_1786_1_1040 Bool.true Bool.true (ec12990_1786_1_1874 e ec_h0)

private theorem ec12990_1786_1_1883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_516 ec12990_1786_1_949) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1558 e (ec12990_1786_1_1853 e)

private theorem ec12990_1786_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_882 ec12990_1786_1_936) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1847 e ec_h0 (ec12990_1786_1_1638 e ec_h0)

private theorem ec12990_1786_1_1891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_876 ec12990_1786_1_986) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1389 e (ec12990_1786_1_1871 e)

private theorem ec12990_1786_1_1892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1021 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1024 ec12990_1786_1_1021) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_1024 ec12990_1786_1_1021 Bool.false Bool.false (ec12990_1786_1_1891 e)

private theorem ec12990_1786_1_1893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_762 ec12990_1786_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1730 e (ec12990_1786_1_1829 e ec_h0)

private theorem ec12990_1786_1_1907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_905 ec12990_1786_1_979) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1803 e ec_h0 (ec12990_1786_1_1883 e)

private theorem ec12990_1786_1_1908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1087 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1025 ec12990_1786_1_1087) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_1025 ec12990_1786_1_1087 Bool.true Bool.false (ec12990_1786_1_1907 e ec_h0)

private theorem ec12990_1786_1_1912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_870 ec12990_1786_1_1004) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1839 e (ec12990_1786_1_1888 e ec_h0)

private theorem ec12990_1786_1_1916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1024 ec12990_1786_1_1021) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1892 e (ec12990_1786_1_1893 e ec_h0)

private theorem ec12990_1786_1_1921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_977 ec12990_1786_1_1040) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1875 e ec_h0 (ec12990_1786_1_1912 e ec_h0)

private theorem ec12990_1786_1_1922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1092 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1081 ec12990_1786_1_1092) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_1081 ec12990_1786_1_1092 Bool.true Bool.true (ec12990_1786_1_1921 e ec_h0)

private theorem ec12990_1786_1_1925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1025 ec12990_1786_1_1087) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1908 e ec_h0 (ec12990_1786_1_1916 e ec_h0)

private theorem ec12990_1786_1_1927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1166 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_1141 ec12990_1786_1_1166 Bool.true Bool.true (ec12990_1786_1_1925 e ec_h0)

private theorem ec12990_1786_1_1933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) → @LT.lt Real Real.instLT (ec12990_1786_1_352 e) (ec12990_1786_1_709 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec12990_1786_1_709 e) (ec12990_1786_1_352 e) h

private theorem ec12990_1786_1_1934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_709 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec12990_1786_1_352 e) (ec12990_1786_1_709 e) (ec12990_1786_1_1933 e h) (ec12990_1786_1_770 e ec_h0)

private theorem ec12990_1786_1_1935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_108 e) (ec12990_1786_1_647 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_108 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_647 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_1786_1_108 e) (ec12990_1786_1_647 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_352 e) (ec12990_1786_1_709 e) ((ec12990_1786_1_329 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec12990_1786_1_76 e) ec12990_1786_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_28 e) (ec12990_1786_1_229 e ec_h0))) (ec12990_1786_1_1933 e h))

private theorem ec12990_1786_1_1936_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec12990_1786_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e))) ↦ ec12990_1786_1_1204 e ec_h0 (ec12990_1786_1_1588 e (ec12990_1786_1_1927 e ec_h0 (ec12990_1786_1_1922 e ec_h0 (ec12990_1786_1_1126 e ec12990_1786_1_1060 ec12990_1786_1_1006 Bool.true Bool.true (ec12990_1786_1_1126 e ec12990_1786_1_953 ec12990_1786_1_998 Bool.false Bool.true (ec12990_1786_1_1132 e ec12990_1786_1_952 Bool.false (nat_lit 65535999) (ec12990_1786_1_1408 e (ec12990_1786_1_1935 e ec_h0 h))) (ec12990_1786_1_1777 e ec_h0 (ec12990_1786_1_1132 e ec12990_1786_1_848 Bool.true (nat_lit 65535999) (ec12990_1786_1_1433 e (ec12990_1786_1_1934 e ec_h0 h))))) (ec12990_1786_1_1747 e ec_h0 (ec12990_1786_1_1126 e ec12990_1786_1_843 ec12990_1786_1_816 Bool.true Bool.false (ec12990_1786_1_1132 e ec12990_1786_1_838 Bool.true (nat_lit 699) (ec12990_1786_1_1534 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec12990_1786_1_647 e) (ec12990_1786_1_52 e) (ec12990_1786_1_1205 e ec_h0 (ec12990_1786_1_1327 e (ec12990_1786_1_1824 e ec_h0 (ec12990_1786_1_1727 e ec_h0 (ec12990_1786_1_1052 e ec12990_1786_1_834 ec12990_1786_1_864 Bool.false Bool.true (ec12990_1786_1_1053 e ec12990_1786_1_831 Bool.false (nat_lit 65535999) (ec12990_1786_1_1256 e (ec12990_1786_1_1935 e ec_h0 h))) (ec12990_1786_1_1052 e ec12990_1786_1_695 ec12990_1786_1_615 Bool.true Bool.true (ec12990_1786_1_1053 e ec12990_1786_1_679 Bool.true (nat_lit 65535999) (ec12990_1786_1_1254 e (ec12990_1786_1_1934 e ec_h0 h))) (ec12990_1786_1_1448 e ec_h0)))))))))) (ec12990_1786_1_1702 e ec_h0)))))))

end Demo

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1936_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1936_s841_oai
