-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.mass_bound_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:54:56.118195+00:00
-- url     : https://prove2.me/submissions/85c12368-d589-4361-ab12-c24c56e27f27

import Lean
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7f.hex_0a.Def_OAIQ846ER019
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_71.hex_b4.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Formula_ec7940_1180_1_1508_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Params
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the clock construction

Finite quantitative estimates are collected separately from checking them under asymptotic
hypotheses. `Params` contains the inputs to these estimates. In addition to parameters from
the paper (`q` prime, `m` multiplicity, `M` a bound for Seed geometry) it includes a convenient
slack parameter `B`: this can be taken polylogarithmic in `m`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

namespace Params

variable (p : Params)

/-- Shorthand to pass all lower bounds to `scl`. -/
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩

/-- Shorthand to pass all bounds to `scl`. -/
theorem bounds :
    (1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M) ∧
    ((p.m : ℝ) ≤ Real.exp p.B ∧ p.M ≤ Real.exp p.B) :=
  ⟨p.lower, p.m_upper, p.M_upper⟩

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Rep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Representability calculus for the correction formula

We shall use Newton doubling to compute window coefficients by small formulas.
Here `Rep n c x` means representability by a formula meeting a certain budget.
Values `x` are matrices depending on letter inputs; the formula must work uniformly
over any ring in `Type` and any assignment of letter matrices with the given cell indices.

The budget includes a proxy `n` for number of rounds and charges `c` including degree `d`.
In the application `n` will be polylogarithmic in the multiplicity `m`. We arrange that

* one round can pay for any of: a sum (in positive degree; #terms within a fixed
  quasi-polynomial bound), an integer coefficient (of a size according to degree),
  or masking (in positive degree);
* **products are free** — charges add, but it costs no extra rounds.

Key to this last property is that both our bounds are extensive in the degree.
For `v = D^n` where `D` is that quasi-polynomial bound, we require
`leaves ≤ v*d` and `mass ≤ v^d`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

lemma Setup.base_ge (p : Setup) : 100 ≤ p.base :=
  le_trans (le_max_left ..) (le_max_left ..)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

local infixl:65 " +ₗ " => RealTerm.add
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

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

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section
variable (P : Prop) (a b : ℝ)

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Assemble
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assemble the correction formula

Apply the calculus to the template term-by-term. We score_approx one round on
integer coefficients and one round on their sum. Finally we check the
mass and leaf estimates, taking more rounds than necessary for simplicity.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

variable (p : Setup)

private theorem ec7940_839_1_10 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (Real.exp (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (Real.exp (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

private theorem ec7940_839_1_16 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_839_1_10 p).1

private theorem ec7940_839_1_37 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_839_1_26) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_839_1_26 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_839_1_26

private theorem ec7940_839_1_114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec7940_839_1_26) (@Nat.cast Real Real.instNatCast (ec7940_839_1_11 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_839_1_26 (ec7940_839_1_11 p) (ec7940_839_1_16 p).1

private theorem ec7940_839_1_156 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec7940_839_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec7940_839_1_46)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_839_1_75 ec7940_839_1_46 Bool.false (nat_lit 1000000) (nat_lit 0) ec7940_839_1_37

private theorem ec7940_839_1_177 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

private theorem ec7940_839_1_181 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 ec7940_839_1_34 ec7940_839_1_154 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

private theorem ec7940_839_1_184 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

private theorem ec7940_839_1_326 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 ec7940_839_1_7 ec7940_839_1_98 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98 ec7940_839_1_181

private theorem ec7940_839_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_171 (ec7940_839_1_441 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_171 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_171 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_839_1_446 p)

private theorem ec7940_839_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_839_1_446 p)

private theorem ec7940_839_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_839_1_446 p)

private theorem ec7940_839_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_839_1_446 p)

private theorem ec7940_839_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_839_1_446 p)

private theorem ec7940_839_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_839_1_446 p)

private theorem ec7940_839_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_839_1_446 p)

private theorem ec7940_839_1_483 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_75 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154 (Nat.add ec7940_839_1_112 ec7940_839_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_75 (nat_lit 0) (ec7940_839_1_38 ec7940_839_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_839_1_178) (ec7940_839_1_184 ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98 ec7940_839_1_181) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_839_1_178 ec7940_839_1_112 ec7940_839_1_132 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_839_1_178 ec7940_839_1_81 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_839_1_178 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_839_1_46 (nat_lit 0) ec7940_839_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_839_1_178) (ec7940_839_1_177 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_839_1_326) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_839_1_178 ec7940_839_1_73 ec7940_839_1_75 ec7940_839_1_80 ec7940_839_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_839_1_178 ec7940_839_1_46 ec7940_839_1_61 (nat_lit 1000000) (ec7940_839_1_184 (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_839_1_326)) (ec7940_839_1_177 ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98 ec7940_839_1_181) ec7940_839_1_156))

private theorem ec7940_839_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_166 (ec7940_839_1_434 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_166 (ec7940_839_1_160 p) (ec7940_839_1_434 p) (ec7940_839_1_442 p)

private theorem ec7940_839_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_164 (ec7940_839_1_433 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p)

private theorem ec7940_839_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_144 (ec7940_839_1_429 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_144 ec7940_839_1_143 (ec7940_839_1_429 p) (ec7940_839_1_495 p)

private theorem ec7940_839_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_141 (ec7940_839_1_427 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p) (ec7940_839_1_497 p)

private theorem ec7940_839_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_127 (ec7940_839_1_417 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_127 (ec7940_839_1_227 p) (ec7940_839_1_417 p) (ec7940_839_1_498 p)

private theorem ec7940_839_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_122 (ec7940_839_1_410 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_122 ec7940_839_1_20 (ec7940_839_1_410 p) (ec7940_839_1_500 p)

private theorem ec7940_839_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_117 (ec7940_839_1_404 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_117 (ec7940_839_1_71 p) (ec7940_839_1_404 p) (ec7940_839_1_501 p)

private theorem ec7940_839_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_116 (ec7940_839_1_394 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_116 (ec7940_839_1_70 p) (ec7940_839_1_394 p) (ec7940_839_1_504 p)

private theorem ec7940_839_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_103 (ec7940_839_1_378 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_103 ec7940_839_1_96 (ec7940_839_1_378 p) (ec7940_839_1_505 p)

private theorem ec7940_839_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_89 (ec7940_839_1_365 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_89 ec7940_839_1_17 (ec7940_839_1_365 p) (ec7940_839_1_507 p)

private theorem ec7940_839_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_67 ec7940_839_1_279 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_67 (ec7940_839_1_284 p) ec7940_839_1_279 (ec7940_839_1_508 p)

private theorem ec7940_839_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_171 ec7940_839_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_445 p ec7940_839_1_24 ec7940_839_1_137 ec7940_839_1_159 (ec7940_839_1_510 p)

private theorem ec7940_839_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) ec7940_839_1_290 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_454 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) ec7940_839_1_207 ec7940_839_1_290 (ec7940_839_1_447 p ec7940_839_1_137 ec7940_839_1_195 (nat_lit 594) (ec7940_839_1_511 p))

private theorem ec7940_839_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22)) (Nat.add ec7940_839_1_222 ec7940_839_1_277) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_453 p ec7940_839_1_40 ec7940_839_1_22 ec7940_839_1_222 ec7940_839_1_277 (ec7940_839_1_447 p ec7940_839_1_17 ec7940_839_1_215 (nat_lit 6) (ec7940_839_1_445 p ec7940_839_1_89 ec7940_839_1_17 (ec7940_839_1_365 p) (ec7940_839_1_507 p))) (ec7940_839_1_445 p ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p) (ec7940_839_1_497 p))

private theorem ec7940_839_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_519 p (ec7940_839_1_456 p ec7940_839_1_21 ec7940_839_1_285 (nat_lit 256) (ec7940_839_1_443 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p)))

private theorem ec7940_839_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_543 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_839_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) ec7940_839_1_20 ec7940_839_1_262 → @Eq Real ec7940_839_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_340 ec7940_839_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_451 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22) ec7940_839_1_20 ec7940_839_1_340 ec7940_839_1_262 (ec7940_839_1_542 p)

private theorem ec7940_839_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_839_1_96 (ec7940_839_1_70 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_223 ec7940_839_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_454 p ec7940_839_1_96 (ec7940_839_1_70 p) ec7940_839_1_223 ec7940_839_1_236 (ec7940_839_1_445 p ec7940_839_1_103 ec7940_839_1_96 (ec7940_839_1_378 p) (ec7940_839_1_505 p)) (ec7940_839_1_443 p ec7940_839_1_116 (ec7940_839_1_70 p) (ec7940_839_1_394 p) (ec7940_839_1_504 p))

private theorem ec7940_839_1_574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_223 ec7940_839_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_566 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec7940_839_1_75 (ec7940_839_1_45 p) (ec7940_839_1_114 p) ec7940_839_1_483)

private theorem ec7940_839_1_577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_839_1_327) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_449 p ec7940_839_1_327 Bool.false (nat_lit 6399) (ec7940_839_1_574 p)

private theorem ec7940_839_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_839_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_839_1_40 ec7940_839_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_340 ec7940_839_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_554 p (ec7940_839_1_443 p ec7940_839_1_122 ec7940_839_1_20 (ec7940_839_1_410 p) (ec7940_839_1_500 p))

private theorem ec7940_839_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_340 ec7940_839_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_598 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec7940_839_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_362 ec7940_839_1_331) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_448 p ec7940_839_1_362 ec7940_839_1_331 Bool.false Bool.false (ec7940_839_1_449 p ec7940_839_1_359 Bool.false (nat_lit 6399) (ec7940_839_1_451 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_839_1_21) ec7940_839_1_22 ec7940_839_1_294 ec7940_839_1_274 (ec7940_839_1_447 p ec7940_839_1_21 ec7940_839_1_286 (nat_lit 6) (ec7940_839_1_445 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p))) (ec7940_839_1_443 p ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p) (ec7940_839_1_497 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))))) (ec7940_839_1_577 p)

private theorem ec7940_1121_1_10 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

private theorem ec7940_1121_1_40 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_1121_1_30) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_1121_1_30 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1121_1_30

private theorem ec7940_1121_1_90 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1121_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec7940_1121_1_57

private theorem ec7940_1121_1_92 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1121_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec7940_1121_1_57

private theorem ec7940_1121_1_95 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1121_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec7940_1121_1_57

private theorem ec7940_1121_1_103 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1121_1_57), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 s ec7940_1121_1_57 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec7940_1121_1_57

private theorem ec7940_1121_1_110 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1121_1_57) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec7940_1121_1_57 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec7940_1121_1_57

private theorem ec7940_1121_1_170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec7940_1121_1_30) (@Nat.cast Real Real.instNatCast (ec7940_1121_1_0 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_1121_1_30 (ec7940_1121_1_0 p) (ec7940_1121_1_10 p).1

private theorem ec7940_1121_1_229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec7940_1121_1_224 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1121_1_224 p))) (ec7940_1121_1_224 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1121_1_224 p)

private theorem ec7940_1121_1_269 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230

private theorem ec7940_1121_1_272 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230

private theorem ec7940_1121_1_273 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230 ec7940_1121_1_35 ec7940_1121_1_230 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230

private theorem ec7940_1121_1_285 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268 ec7940_1121_1_52 ec7940_1121_1_268 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268

private theorem ec7940_1121_1_287 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268

private theorem ec7940_1121_1_288 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268

private theorem ec7940_1121_1_289 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268

private theorem ec7940_1121_1_291 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_286 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_286 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1121_1_286

private theorem ec7940_1121_1_293 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_286 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_286 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1121_1_286

private theorem ec7940_1121_1_295 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_286 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_286 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1121_1_286

private theorem ec7940_1121_1_300 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 ec7940_1121_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57 ec7940_1121_1_281) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_57 d) :=
  ec7940_1121_1_95 ec7940_1121_1_281

private theorem ec7940_1121_1_301 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 ec7940_1121_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 ec7940_1121_1_281 d t :=
  ec7940_1121_1_90 ec7940_1121_1_281

private theorem ec7940_1121_1_302 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 ec7940_1121_1_281 ec7940_1121_1_57 ec7940_1121_1_281 :=
  ec7940_1121_1_103 ec7940_1121_1_281

private theorem ec7940_1121_1_303 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 ec7940_1121_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57 ec7940_1121_1_281) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_57 d) :=
  ec7940_1121_1_92 ec7940_1121_1_281

private theorem ec7940_1121_1_305 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_304 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1121_1_304

private theorem ec7940_1121_1_306 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1121_1_304

private theorem ec7940_1121_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 138504105361408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 138504105361408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 138504105361408) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p)

private theorem ec7940_1121_1_309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p) ec7940_1121_1_48 (ec7940_1121_1_284 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p)

private theorem ec7940_1121_1_311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 138504105361408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 138504105361408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 138504105361408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_48 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p)

private theorem ec7940_1121_1_312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 138504105361408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 138504105361408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 138504105361408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_48 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p)

private theorem ec7940_1121_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_310 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_310 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1121_1_310 p)

private theorem ec7940_1121_1_316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_310 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_310 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_310 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1121_1_310 p)

private theorem ec7940_1121_1_317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_310 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_310 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1121_1_310 p)

private theorem ec7940_1121_1_318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_310 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_310 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_310 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1121_1_310 p)

private theorem ec7940_1121_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_310 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_310 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1121_1_310 p)

private theorem ec7940_1121_1_320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 (ec7940_1121_1_292 p) ec7940_1121_1_57 (ec7940_1121_1_292 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_103 (ec7940_1121_1_292 p)

private theorem ec7940_1121_1_321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 (ec7940_1121_1_292 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57 (ec7940_1121_1_292 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_57 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_95 (ec7940_1121_1_292 p)

private theorem ec7940_1121_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 (ec7940_1121_1_292 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 (ec7940_1121_1_292 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_90 (ec7940_1121_1_292 p)

private theorem ec7940_1121_1_324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 (ec7940_1121_1_292 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57 (ec7940_1121_1_292 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_57 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_92 (ec7940_1121_1_292 p)

private theorem ec7940_1121_1_325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_323 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1121_1_323 p)

private theorem ec7940_1121_1_326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1121_1_323 p)

private theorem ec7940_1121_1_328 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299

private theorem ec7940_1121_1_329 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299

private theorem ec7940_1121_1_330 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299 ec7940_1121_1_102 ec7940_1121_1_299 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299

private theorem ec7940_1121_1_332 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299

private theorem ec7940_1121_1_333 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_331 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_331 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_331 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1121_1_331

private theorem ec7940_1121_1_334 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_331 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1121_1_331

private theorem ec7940_1121_1_335 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_331 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_331 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1121_1_331

private theorem ec7940_1121_1_337 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1121_1_331

private theorem ec7940_1121_1_338 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_331 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_331 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1121_1_331

private theorem ec7940_1121_1_339 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313

private theorem ec7940_1121_1_340 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313 ec7940_1121_1_53 ec7940_1121_1_313 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313

private theorem ec7940_1121_1_343 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313

private theorem ec7940_1121_1_344 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307

private theorem ec7940_1121_1_345 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307

private theorem ec7940_1121_1_346 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313

private theorem ec7940_1121_1_347 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307 ec7940_1121_1_55 ec7940_1121_1_307 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307

private theorem ec7940_1121_1_348 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307

private theorem ec7940_1121_1_349 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_341 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_341 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1121_1_341

private theorem ec7940_1121_1_350 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_341 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1121_1_341

private theorem ec7940_1121_1_351 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1121_1_341

private theorem ec7940_1121_1_352 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_342 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_342 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1121_1_342

private theorem ec7940_1121_1_353 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_342 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_342 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1121_1_342

private theorem ec7940_1121_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 107375231076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 107375231076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 107375231076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p)

private theorem ec7940_1121_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 107375231076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 107375231076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 107375231076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_54 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p)

private theorem ec7940_1121_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p) ec7940_1121_1_54 (ec7940_1121_1_336 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p)

private theorem ec7940_1121_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 107375231076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 107375231076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 107375231076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_54 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p)

private theorem ec7940_1121_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_358 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_358 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1121_1_358 p)

private theorem ec7940_1121_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_358 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_358 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1121_1_358 p)

private theorem ec7940_1121_1_365 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1121_1_41) ec7940_1121_1_145 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1121_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1121_1_41)) (Nat.mul n ec7940_1121_1_145) :=
  ec7940_1121_1_337 ec7940_1121_1_41 ec7940_1121_1_145

private theorem ec7940_1121_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73015558244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73015558244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73015558244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_47 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p)

private theorem ec7940_1121_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p) ec7940_1121_1_47 (ec7940_1121_1_362 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p)

private theorem ec7940_1121_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73015558244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73015558244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73015558244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_47 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p)

private theorem ec7940_1121_1_370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73015558244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73015558244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73015558244) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p)

private theorem ec7940_1121_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1179748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1179748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1179748) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_56 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p)

private theorem ec7940_1121_1_372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1179748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1179748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1179748) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p)

private theorem ec7940_1121_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1179748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1179748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1179748) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_56 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p)

private theorem ec7940_1121_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_369 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_369 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1121_1_369 p)

private theorem ec7940_1121_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_369 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1121_1_369 p)

private theorem ec7940_1121_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p) ec7940_1121_1_56 (ec7940_1121_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p)

private theorem ec7940_1121_1_378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1121_1_369 p)

private theorem ec7940_1121_1_379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p) ec7940_1121_1_51 (ec7940_1121_1_364 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p)

private theorem ec7940_1121_1_380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_51 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p)

private theorem ec7940_1121_1_381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_51 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p)

private theorem ec7940_1121_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1121_1_373 p)

private theorem ec7940_1121_1_383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_373 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1121_1_373 p)

private theorem ec7940_1121_1_384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p)

private theorem ec7940_1121_1_386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_385 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_385 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1121_1_385 p)

private theorem ec7940_1121_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_385 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_385 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1121_1_385 p)

private theorem ec7940_1121_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_385 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_385 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_385 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1121_1_385 p)

private theorem ec7940_1121_1_389 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230 ec7940_1121_1_4 ec7940_1121_1_127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230 ec7940_1121_1_4 ec7940_1121_1_62 ec7940_1121_1_127 ec7940_1121_1_273

private theorem ec7940_1121_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_369 p) ec7940_1121_1_41 ec7940_1121_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1121_1_41) (Nat.mul n ec7940_1121_1_93) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_376 p ec7940_1121_1_41 ec7940_1121_1_93

private theorem ec7940_1121_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_385 p) ec7940_1121_1_41 ec7940_1121_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1121_1_385 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1121_1_41) (Nat.mul n ec7940_1121_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_387 p ec7940_1121_1_41 ec7940_1121_1_101

private theorem ec7940_1121_1_393 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268 ec7940_1121_1_31 ec7940_1121_1_221 :=
  ec7940_1121_1_289 ec7940_1121_1_31 ec7940_1121_1_21 ec7940_1121_1_221 ec7940_1121_1_285

private theorem ec7940_1121_1_394 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 ec7940_1121_1_281 ec7940_1121_1_25 ec7940_1121_1_246 :=
  ec7940_1121_1_301 ec7940_1121_1_25 ec7940_1121_1_19 ec7940_1121_1_246 ec7940_1121_1_302

private theorem ec7940_1121_1_395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p) ec7940_1121_1_34 (ec7940_1121_1_227 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_308 p ec7940_1121_1_34 (ec7940_1121_1_76 p) (ec7940_1121_1_227 p) (ec7940_1121_1_309 p)

private theorem ec7940_1121_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 (ec7940_1121_1_292 p) ec7940_1121_1_25 ec7940_1121_1_246 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_322 p ec7940_1121_1_25 (ec7940_1121_1_76 p) ec7940_1121_1_246 (ec7940_1121_1_320 p)

private theorem ec7940_1121_1_397 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299 ec7940_1121_1_49 ec7940_1121_1_270 :=
  ec7940_1121_1_332 ec7940_1121_1_49 ec7940_1121_1_21 ec7940_1121_1_270 ec7940_1121_1_330

private theorem ec7940_1121_1_398 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313 ec7940_1121_1_24 ec7940_1121_1_280 :=
  ec7940_1121_1_339 ec7940_1121_1_24 ec7940_1121_1_20 ec7940_1121_1_280 ec7940_1121_1_340

private theorem ec7940_1121_1_399 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307 ec7940_1121_1_23 ec7940_1121_1_219 :=
  ec7940_1121_1_345 ec7940_1121_1_23 ec7940_1121_1_222 ec7940_1121_1_219 ec7940_1121_1_347

private theorem ec7940_1121_1_400 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268 ec7940_1121_1_2 ec7940_1121_1_124 :=
  ec7940_1121_1_289 ec7940_1121_1_2 ec7940_1121_1_18 ec7940_1121_1_124 ec7940_1121_1_393

private theorem ec7940_1121_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p) ec7940_1121_1_32 (ec7940_1121_1_231 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_355 p ec7940_1121_1_32 (ec7940_1121_1_234 p) (ec7940_1121_1_231 p) (ec7940_1121_1_357 p)

private theorem ec7940_1121_1_402 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 ec7940_1121_1_281 ec7940_1121_1_3 ec7940_1121_1_139 :=
  ec7940_1121_1_301 ec7940_1121_1_3 ec7940_1121_1_119 ec7940_1121_1_139 ec7940_1121_1_394

private theorem ec7940_1121_1_403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p) ec7940_1121_1_15 ec7940_1121_1_123 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_308 p ec7940_1121_1_15 (ec7940_1121_1_81 p) ec7940_1121_1_123 (ec7940_1121_1_395 p)

private theorem ec7940_1121_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1121_1_57 (ec7940_1121_1_292 p) ec7940_1121_1_3 ec7940_1121_1_139 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_322 p ec7940_1121_1_3 ec7940_1121_1_119 ec7940_1121_1_139 (ec7940_1121_1_396 p)

private theorem ec7940_1121_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p) ec7940_1121_1_29 (ec7940_1121_1_294 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_370 p ec7940_1121_1_29 (ec7940_1121_1_224 p) (ec7940_1121_1_294 p) (ec7940_1121_1_367 p)

private theorem ec7940_1121_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p) ec7940_1121_1_26 (ec7940_1121_1_296 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_372 p ec7940_1121_1_26 (ec7940_1121_1_224 p) (ec7940_1121_1_296 p) (ec7940_1121_1_377 p)

private theorem ec7940_1121_1_407 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307 ec7940_1121_1_1 ec7940_1121_1_129 :=
  ec7940_1121_1_345 ec7940_1121_1_1 ec7940_1121_1_18 ec7940_1121_1_129 ec7940_1121_1_399

private theorem ec7940_1121_1_408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p) ec7940_1121_1_33 (ec7940_1121_1_290 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_384 p ec7940_1121_1_33 (ec7940_1121_1_245 p) (ec7940_1121_1_290 p) (ec7940_1121_1_379 p)

private theorem ec7940_1121_1_409 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299 ec7940_1121_1_27 ec7940_1121_1_220 :=
  ec7940_1121_1_332 ec7940_1121_1_27 ec7940_1121_1_20 ec7940_1121_1_220 ec7940_1121_1_397

private theorem ec7940_1121_1_410 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313 ec7940_1121_1_14 ec7940_1121_1_150 :=
  ec7940_1121_1_339 ec7940_1121_1_14 ec7940_1121_1_222 ec7940_1121_1_150 ec7940_1121_1_398

private theorem ec7940_1121_1_411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p)) ec7940_1121_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_48 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_312 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 138504105361408)) (ec7940_1121_1_403 p)

private theorem ec7940_1121_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p) ec7940_1121_1_6 ec7940_1121_1_140 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_355 p ec7940_1121_1_6 (ec7940_1121_1_81 p) ec7940_1121_1_140 (ec7940_1121_1_401 p)

private theorem ec7940_1121_1_413 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299 ec7940_1121_1_11 ec7940_1121_1_159 :=
  ec7940_1121_1_332 ec7940_1121_1_11 ec7940_1121_1_19 ec7940_1121_1_159 ec7940_1121_1_409

private theorem ec7940_1121_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p) ec7940_1121_1_12 ec7940_1121_1_148 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_370 p ec7940_1121_1_12 (ec7940_1121_1_234 p) ec7940_1121_1_148 (ec7940_1121_1_405 p)

private theorem ec7940_1121_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p) ec7940_1121_1_5 ec7940_1121_1_162 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_372 p ec7940_1121_1_5 (ec7940_1121_1_245 p) ec7940_1121_1_162 (ec7940_1121_1_406 p)

private theorem ec7940_1121_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p) ec7940_1121_1_16 ec7940_1121_1_143 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_384 p ec7940_1121_1_16 (ec7940_1121_1_228 p) ec7940_1121_1_143 (ec7940_1121_1_408 p)

private theorem ec7940_1121_1_417 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1121_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_102 (nat_lit 1)) :=
  ec7940_1121_1_329 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec7940_1121_1_413

private theorem ec7940_1121_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p)) ec7940_1121_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_47 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_366 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73015558244)) (ec7940_1121_1_414 p)

private theorem ec7940_1121_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p)) ec7940_1121_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_51 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_381 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456852)) (ec7940_1121_1_416 p)

private theorem ec7940_1121_1_420 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1121_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230 (Nat.add ec7940_1121_1_169 ec7940_1121_1_217) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1121_1_62 (nat_lit 0) (ec7940_1121_1_37 ec7940_1121_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1121_1_271) (ec7940_1121_1_269 ec7940_1121_1_4 ec7940_1121_1_62 ec7940_1121_1_127 ec7940_1121_1_273) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1121_1_271 ec7940_1121_1_169 ec7940_1121_1_217 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1121_1_271 ec7940_1121_1_89 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1121_1_271 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1121_1_41 (nat_lit 0) ec7940_1121_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1121_1_271) (ec7940_1121_1_272 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1121_1_389) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1121_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_1121_1_41) ec7940_1121_1_62 ec7940_1121_1_104 ec7940_1121_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1121_1_271 ec7940_1121_1_41 ec7940_1121_1_58 (nat_lit 1000000) (ec7940_1121_1_269 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1121_1_389)) (ec7940_1121_1_272 ec7940_1121_1_4 ec7940_1121_1_62 ec7940_1121_1_127 ec7940_1121_1_273) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1121_1_62 ec7940_1121_1_41 Bool.false (nat_lit 1000000) (nat_lit 0) ec7940_1121_1_40)))

private theorem ec7940_1121_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_331 (Nat.add ec7940_1121_1_277 ec7940_1121_1_390) (Bool.or Bool.true Bool.true) :=
  ec7940_1121_1_333 ec7940_1121_1_277 ec7940_1121_1_390 Bool.true Bool.true (ec7940_1121_1_338 ec7940_1121_1_274 Bool.true (nat_lit 38399) (ec7940_1121_1_335 ec7940_1121_1_84 ec7940_1121_1_44 ec7940_1121_1_177 ec7940_1121_1_216 (ec7940_1121_1_365 (nat_lit 69) ec7940_1121_1_417) (ec7940_1121_1_334 ec7940_1121_1_20 ec7940_1121_1_209 (nat_lit 100) (ec7940_1121_1_328 ec7940_1121_1_27 ec7940_1121_1_20 ec7940_1121_1_220 ec7940_1121_1_397)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313 (Nat.add ec7940_1121_1_232 ec7940_1121_1_255) ec7940_1121_1_84 ec7940_1121_1_44 (Nat.mul (nat_lit 69) ec7940_1121_1_100) (Nat.mul (nat_lit 100) ec7940_1121_1_192) (ec7940_1121_1_352 ec7940_1121_1_41 ec7940_1121_1_100 (nat_lit 69) (ec7940_1121_1_346 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec7940_1121_1_410)) (ec7940_1121_1_353 ec7940_1121_1_20 ec7940_1121_1_192 (nat_lit 100) (ec7940_1121_1_343 ec7940_1121_1_24 ec7940_1121_1_20 ec7940_1121_1_280 ec7940_1121_1_340)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1121_1_342 ec7940_1121_1_232 ec7940_1121_1_255 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1121_1_342 ec7940_1121_1_84 ec7940_1121_1_223 ec7940_1121_1_126 ec7940_1121_1_190 (ec7940_1121_1_353 ec7940_1121_1_41 ec7940_1121_1_97 (nat_lit 69) (ec7940_1121_1_343 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec7940_1121_1_410)) (ec7940_1121_1_352 ec7940_1121_1_222 ec7940_1121_1_138 (nat_lit 100) (ec7940_1121_1_346 ec7940_1121_1_14 ec7940_1121_1_222 ec7940_1121_1_150 ec7940_1121_1_398)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1121_1_342 ec7940_1121_1_240 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1121_1_342 ec7940_1121_1_222 ec7940_1121_1_20 ec7940_1121_1_152 ec7940_1121_1_183 (ec7940_1121_1_343 ec7940_1121_1_14 ec7940_1121_1_222 ec7940_1121_1_150 ec7940_1121_1_398) (ec7940_1121_1_346 ec7940_1121_1_24 ec7940_1121_1_20 ec7940_1121_1_280 ec7940_1121_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec7940_1121_1_333 ec7940_1121_1_279 ec7940_1121_1_327 Bool.true Bool.false (ec7940_1121_1_338 ec7940_1121_1_276 Bool.true (nat_lit 99) (ec7940_1121_1_335 ec7940_1121_1_86 ec7940_1121_1_38 ec7940_1121_1_176 ec7940_1121_1_218 (ec7940_1121_1_365 (nat_lit 61479) ec7940_1121_1_417) (ec7940_1121_1_334 ec7940_1121_1_21 ec7940_1121_1_214 (nat_lit 6400) (ec7940_1121_1_328 ec7940_1121_1_49 ec7940_1121_1_21 ec7940_1121_1_270 ec7940_1121_1_330)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268 (Nat.add ec7940_1121_1_262 ec7940_1121_1_265) ec7940_1121_1_86 ec7940_1121_1_38 (Nat.mul (nat_lit 61479) ec7940_1121_1_99) (Nat.mul (nat_lit 6400) ec7940_1121_1_194) (ec7940_1121_1_295 ec7940_1121_1_41 ec7940_1121_1_99 (nat_lit 61479) (ec7940_1121_1_287 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec7940_1121_1_400)) (ec7940_1121_1_291 ec7940_1121_1_21 ec7940_1121_1_194 (nat_lit 6400) (ec7940_1121_1_288 ec7940_1121_1_31 ec7940_1121_1_21 ec7940_1121_1_221 ec7940_1121_1_285)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1121_1_286 ec7940_1121_1_262 ec7940_1121_1_265 Bool.true Bool.false (ec7940_1121_1_293 ec7940_1121_1_239 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1121_1_286 ec7940_1121_1_66 ec7940_1121_1_42 ec7940_1121_1_155 ec7940_1121_1_171 (ec7940_1121_1_291 ec7940_1121_1_41 ec7940_1121_1_96 (nat_lit 20493) (ec7940_1121_1_288 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec7940_1121_1_400)) (ec7940_1121_1_295 ec7940_1121_1_18 ec7940_1121_1_141 (nat_lit 12800) (ec7940_1121_1_287 ec7940_1121_1_2 ec7940_1121_1_18 ec7940_1121_1_124 ec7940_1121_1_393)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307 (Nat.add ec7940_1121_1_264 ec7940_1121_1_275) ec7940_1121_1_66 ec7940_1121_1_42 (Nat.mul (nat_lit 20493) ec7940_1121_1_107) (Nat.mul (nat_lit 12800) ec7940_1121_1_157) (ec7940_1121_1_350 ec7940_1121_1_41 ec7940_1121_1_107 (nat_lit 20493) (ec7940_1121_1_348 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec7940_1121_1_407)) (ec7940_1121_1_351 ec7940_1121_1_18 ec7940_1121_1_157 (nat_lit 12800) (ec7940_1121_1_344 ec7940_1121_1_1 ec7940_1121_1_18 ec7940_1121_1_129 ec7940_1121_1_399)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1121_1_341 ec7940_1121_1_264 ec7940_1121_1_275 Bool.true Bool.false (ec7940_1121_1_349 ec7940_1121_1_251 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1121_1_341 ec7940_1121_1_84 ec7940_1121_1_223 ec7940_1121_1_166 ec7940_1121_1_207 (ec7940_1121_1_351 ec7940_1121_1_41 ec7940_1121_1_111 (nat_lit 69) (ec7940_1121_1_344 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec7940_1121_1_407)) (ec7940_1121_1_350 ec7940_1121_1_222 ec7940_1121_1_182 (nat_lit 100) (ec7940_1121_1_348 ec7940_1121_1_23 ec7940_1121_1_222 ec7940_1121_1_219 ec7940_1121_1_347)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec7940_1121_1_349 ec7940_1121_1_263 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec7940_1121_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1121_1_222) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1121_1_18) ec7940_1121_1_204 ec7940_1121_1_173 (ec7940_1121_1_351 ec7940_1121_1_222 ec7940_1121_1_172 (nat_lit 594) (ec7940_1121_1_344 ec7940_1121_1_23 ec7940_1121_1_222 ec7940_1121_1_219 ec7940_1121_1_347)) (ec7940_1121_1_350 ec7940_1121_1_18 ec7940_1121_1_147 (nat_lit 256) (ec7940_1121_1_348 ec7940_1121_1_1 ec7940_1121_1_18 ec7940_1121_1_129 ec7940_1121_1_399)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec7940_1121_1_293 ec7940_1121_1_248 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1121_1_286 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1121_1_18) ec7940_1121_1_21 ec7940_1121_1_178 ec7940_1121_1_195 (ec7940_1121_1_291 ec7940_1121_1_18 ec7940_1121_1_156 (nat_lit 6) (ec7940_1121_1_288 ec7940_1121_1_2 ec7940_1121_1_18 ec7940_1121_1_124 ec7940_1121_1_393)) (ec7940_1121_1_287 ec7940_1121_1_31 ec7940_1121_1_21 ec7940_1121_1_221 ec7940_1121_1_285) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))))))))) (ec7940_1121_1_338 ec7940_1121_1_315 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1121_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1121_1_36 ec7940_1121_1_21) ec7940_1121_1_19 ec7940_1121_1_278 ec7940_1121_1_188 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec7940_1121_1_331 ec7940_1121_1_36 ec7940_1121_1_21 ec7940_1121_1_213 ec7940_1121_1_215 (ec7940_1121_1_337 ec7940_1121_1_20 ec7940_1121_1_205 (nat_lit 6) (ec7940_1121_1_329 ec7940_1121_1_27 ec7940_1121_1_20 ec7940_1121_1_220 ec7940_1121_1_397)) (ec7940_1121_1_329 ec7940_1121_1_49 ec7940_1121_1_21 ec7940_1121_1_270 ec7940_1121_1_330)) (ec7940_1121_1_328 ec7940_1121_1_11 ec7940_1121_1_19 ec7940_1121_1_159 ec7940_1121_1_409) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))))))

private theorem ec7940_1121_1_422 :
    @LT.lt Real Real.instLT ec7940_1121_1_75 ec7940_1121_1_43 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299 (Nat.add ec7940_1121_1_277 ec7940_1121_1_390) ec7940_1121_1_75 ec7940_1121_1_43 (Nat.mul (nat_lit 3519) ec7940_1121_1_122) (Nat.mul (nat_lit 256) ec7940_1121_1_175) (ec7940_1121_1_334 ec7940_1121_1_41 ec7940_1121_1_122 (nat_lit 3519) (ec7940_1121_1_328 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec7940_1121_1_413)) (ec7940_1121_1_337 ec7940_1121_1_19 ec7940_1121_1_175 (nat_lit 256) (ec7940_1121_1_329 ec7940_1121_1_11 ec7940_1121_1_19 ec7940_1121_1_159 ec7940_1121_1_409)) (nat_lit 2499) ((by decide +kernel)) ec7940_1121_1_421

private theorem ec7940_1121_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_304 (Nat.add ec7940_1121_1_151 ec7940_1121_1_210) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1121_1_304 ec7940_1121_1_75 ec7940_1121_1_43 ec7940_1121_1_151 ec7940_1121_1_210 (ec7940_1121_1_306 ec7940_1121_1_41 ec7940_1121_1_116 (nat_lit 3519) (ec7940_1121_1_303 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec7940_1121_1_402)) (ec7940_1121_1_305 ec7940_1121_1_19 ec7940_1121_1_200 (nat_lit 256) (ec7940_1121_1_300 ec7940_1121_1_25 ec7940_1121_1_19 ec7940_1121_1_246 ec7940_1121_1_302)) ec7940_1121_1_422

private theorem ec7940_1121_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_304 ec7940_1121_1_260 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_304 (Nat.add ec7940_1121_1_254 ec7940_1121_1_260) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1121_1_304 ec7940_1121_1_254 ec7940_1121_1_260 Bool.true Bool.false ec7940_1121_1_423

private theorem ec7940_1121_1_425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1121_1_304 (Nat.add ec7940_1121_1_254 ec7940_1121_1_260) (Bool.or Bool.true Bool.false) :=
  ec7940_1121_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1121_1_304 ec7940_1121_1_233 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1121_1_304 ec7940_1121_1_19 ec7940_1121_1_119 ec7940_1121_1_181 ec7940_1121_1_135 (ec7940_1121_1_303 ec7940_1121_1_25 ec7940_1121_1_19 ec7940_1121_1_246 ec7940_1121_1_302) (ec7940_1121_1_300 ec7940_1121_1_3 ec7940_1121_1_119 ec7940_1121_1_139 ec7940_1121_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec7940_1121_1_62 Bool.false (nat_lit 1000000) (nat_lit 1) ec7940_1121_1_40)))

private theorem ec7940_1121_1_426 :
    @LT.lt Real Real.instLT ec7940_1121_1_75 ec7940_1121_1_167 :=
  ec7940_1121_1_110 ec7940_1121_1_281 (Nat.add ec7940_1121_1_254 ec7940_1121_1_260) ec7940_1121_1_75 ec7940_1121_1_167 ec7940_1121_1_146 (Nat.mul (nat_lit 256) ec7940_1121_1_142) (ec7940_1121_1_305 ec7940_1121_1_41 ec7940_1121_1_106 (nat_lit 3519) (ec7940_1121_1_300 (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec7940_1121_1_402)) (ec7940_1121_1_306 ec7940_1121_1_119 ec7940_1121_1_142 (nat_lit 256) (ec7940_1121_1_303 ec7940_1121_1_3 ec7940_1121_1_119 ec7940_1121_1_139 ec7940_1121_1_394)) (nat_lit 0) ((by decide +kernel)) ec7940_1121_1_425

private theorem ec7940_1121_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_323 p) (Nat.add ec7940_1121_1_151 ec7940_1121_1_198) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1121_1_323 p) ec7940_1121_1_75 ec7940_1121_1_167 ec7940_1121_1_151 ec7940_1121_1_198 (ec7940_1121_1_326 p ec7940_1121_1_41 ec7940_1121_1_116 (nat_lit 3519) (ec7940_1121_1_324 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1121_1_404 p))) (ec7940_1121_1_325 p ec7940_1121_1_119 ec7940_1121_1_135 (nat_lit 256) (ec7940_1121_1_321 p ec7940_1121_1_3 ec7940_1121_1_119 ec7940_1121_1_139 (ec7940_1121_1_396 p))) ec7940_1121_1_426

private theorem ec7940_1121_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_323 p) ec7940_1121_1_257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_323 p) (Nat.add ec7940_1121_1_237 ec7940_1121_1_257) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1121_1_323 p) ec7940_1121_1_237 ec7940_1121_1_257 Bool.true Bool.false (ec7940_1121_1_427 p)

private theorem ec7940_1121_1_429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_323 p) (Nat.add ec7940_1121_1_237 ec7940_1121_1_257) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_428 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1121_1_323 p) ec7940_1121_1_243 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1121_1_323 p) ec7940_1121_1_119 (ec7940_1121_1_76 p) ec7940_1121_1_142 ec7940_1121_1_200 (ec7940_1121_1_324 p ec7940_1121_1_3 ec7940_1121_1_119 ec7940_1121_1_139 (ec7940_1121_1_396 p)) (ec7940_1121_1_321 p ec7940_1121_1_25 (ec7940_1121_1_76 p) ec7940_1121_1_246 (ec7940_1121_1_320 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec7940_1121_1_62 (ec7940_1121_1_45 p) (ec7940_1121_1_170 p) ec7940_1121_1_420)))

private theorem ec7940_1121_1_430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1121_1_75 (ec7940_1121_1_117 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_110 (ec7940_1121_1_292 p) (Nat.add ec7940_1121_1_237 ec7940_1121_1_257) ec7940_1121_1_75 (ec7940_1121_1_117 p) ec7940_1121_1_146 (Nat.mul (nat_lit 256) ec7940_1121_1_181) (ec7940_1121_1_325 p ec7940_1121_1_41 ec7940_1121_1_106 (nat_lit 3519) (ec7940_1121_1_321 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1121_1_404 p))) (ec7940_1121_1_326 p (ec7940_1121_1_76 p) ec7940_1121_1_181 (nat_lit 256) (ec7940_1121_1_324 p ec7940_1121_1_25 (ec7940_1121_1_76 p) ec7940_1121_1_246 (ec7940_1121_1_320 p))) (nat_lit 0) ((by decide +kernel)) (ec7940_1121_1_429 p)

private theorem ec7940_1121_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_310 p) (Nat.add ec7940_1121_1_154 ec7940_1121_1_206) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_318 p ec7940_1121_1_75 (ec7940_1121_1_117 p) ec7940_1121_1_154 ec7940_1121_1_206 (ec7940_1121_1_314 p ec7940_1121_1_41 ec7940_1121_1_105 (nat_lit 3519) (ec7940_1121_1_311 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 138504105361408)) (ec7940_1121_1_403 p))) (ec7940_1121_1_319 p (ec7940_1121_1_76 p) ec7940_1121_1_179 (nat_lit 256) (ec7940_1121_1_312 p ec7940_1121_1_34 (ec7940_1121_1_76 p) (ec7940_1121_1_227 p) (ec7940_1121_1_309 p))) (ec7940_1121_1_430 p)

private theorem ec7940_1121_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1121_1_310 p) (Nat.mul (Nat.succ (nat_lit 8589934591)) ec7940_1121_1_253) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_317 p ec7940_1121_1_253 Bool.true (nat_lit 8589934591) (ec7940_1121_1_431 p)

private theorem ec7940_1121_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) ec7940_1121_1_212 (ec7940_1121_1_228 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) ec7940_1121_1_212 (ec7940_1121_1_228 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p) (Nat.add ec7940_1121_1_354 ec7940_1121_1_298) (ec7940_1121_1_316 p ec7940_1121_1_354 ec7940_1121_1_298 Bool.true Bool.true (ec7940_1121_1_316 p ec7940_1121_1_258 ec7940_1121_1_266 Bool.true Bool.true (ec7940_1121_1_317 p ec7940_1121_1_238 Bool.true (nat_lit 255) (ec7940_1121_1_318 p (ec7940_1121_1_118 p) ec7940_1121_1_88 ec7940_1121_1_180 ec7940_1121_1_164 (ec7940_1121_1_314 p (ec7940_1121_1_81 p) ec7940_1121_1_149 (nat_lit 8589934592) (ec7940_1121_1_311 p ec7940_1121_1_15 (ec7940_1121_1_81 p) ec7940_1121_1_123 (ec7940_1121_1_395 p))) (ec7940_1121_1_319 p ec7940_1121_1_41 ec7940_1121_1_94 (nat_lit 17180131353) (ec7940_1121_1_411 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p) (Nat.add ec7940_1121_1_247 ec7940_1121_1_267) (ec7940_1121_1_118 p) ec7940_1121_1_88 (Nat.mul (nat_lit 8589934592) ec7940_1121_1_144) (Nat.mul (nat_lit 17180131353) ec7940_1121_1_108) (ec7940_1121_1_360 p (ec7940_1121_1_81 p) ec7940_1121_1_144 (nat_lit 8589934592) (ec7940_1121_1_356 p ec7940_1121_1_6 (ec7940_1121_1_81 p) ec7940_1121_1_140 (ec7940_1121_1_401 p))) (ec7940_1121_1_361 p ec7940_1121_1_41 ec7940_1121_1_108 (nat_lit 17180131353) (ec7940_1121_1_359 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 107375231076)) (ec7940_1121_1_412 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1121_1_358 p) ec7940_1121_1_247 ec7940_1121_1_267 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1121_1_358 p) (ec7940_1121_1_252 p) ec7940_1121_1_88 ec7940_1121_1_211 ec7940_1121_1_161 (ec7940_1121_1_361 p (ec7940_1121_1_234 p) ec7940_1121_1_196 (nat_lit 1073741824) (ec7940_1121_1_359 p ec7940_1121_1_32 (ec7940_1121_1_234 p) (ec7940_1121_1_231 p) (ec7940_1121_1_357 p))) (ec7940_1121_1_360 p ec7940_1121_1_41 ec7940_1121_1_112 (nat_lit 17180131353) (ec7940_1121_1_356 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 107375231076)) (ec7940_1121_1_412 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p) (Nat.add ec7940_1121_1_250 ec7940_1121_1_297) (ec7940_1121_1_252 p) ec7940_1121_1_88 (Nat.mul (nat_lit 1073741824) ec7940_1121_1_165) (Nat.mul (nat_lit 17180131353) ec7940_1121_1_114) (ec7940_1121_1_376 p (ec7940_1121_1_234 p) ec7940_1121_1_165 (nat_lit 1073741824) (ec7940_1121_1_366 p ec7940_1121_1_12 (ec7940_1121_1_234 p) ec7940_1121_1_148 (ec7940_1121_1_405 p))) (ec7940_1121_1_378 p ec7940_1121_1_41 ec7940_1121_1_114 (nat_lit 17180131353) (ec7940_1121_1_368 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73015558244)) (ec7940_1121_1_414 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1121_1_369 p) ec7940_1121_1_250 ec7940_1121_1_297 Bool.true Bool.true (ec7940_1121_1_375 p (ec7940_1121_1_236 p) ec7940_1121_1_77 ec7940_1121_1_208 ec7940_1121_1_132 (ec7940_1121_1_378 p (ec7940_1121_1_224 p) ec7940_1121_1_199 (nat_lit 16384) (ec7940_1121_1_368 p ec7940_1121_1_29 (ec7940_1121_1_224 p) (ec7940_1121_1_294 p) (ec7940_1121_1_367 p))) (ec7940_1121_1_391 p (nat_lit 262169) (ec7940_1121_1_418 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p) (Nat.add ec7940_1121_1_241 ec7940_1121_1_256) (ec7940_1121_1_236 p) ec7940_1121_1_77 (Nat.mul (nat_lit 16384) ec7940_1121_1_201) (Nat.mul (nat_lit 262169) ec7940_1121_1_98) (ec7940_1121_1_383 p (ec7940_1121_1_224 p) ec7940_1121_1_201 (nat_lit 16384) (ec7940_1121_1_371 p ec7940_1121_1_26 (ec7940_1121_1_224 p) (ec7940_1121_1_296 p) (ec7940_1121_1_377 p))) (ec7940_1121_1_382 p ec7940_1121_1_41 ec7940_1121_1_98 (nat_lit 262169) (ec7940_1121_1_374 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1179748)) (ec7940_1121_1_415 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1121_1_373 p) ec7940_1121_1_241 ec7940_1121_1_256 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1121_1_373 p) (ec7940_1121_1_261 p) ec7940_1121_1_77 ec7940_1121_1_185 ec7940_1121_1_160 (ec7940_1121_1_382 p (ec7940_1121_1_245 p) ec7940_1121_1_133 (nat_lit 16384) (ec7940_1121_1_374 p ec7940_1121_1_5 (ec7940_1121_1_245 p) ec7940_1121_1_162 (ec7940_1121_1_406 p))) (ec7940_1121_1_383 p ec7940_1121_1_41 ec7940_1121_1_91 (nat_lit 262169) (ec7940_1121_1_371 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1179748)) (ec7940_1121_1_415 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p) (Nat.add ec7940_1121_1_225 ec7940_1121_1_283) (ec7940_1121_1_261 p) ec7940_1121_1_77 (Nat.mul (nat_lit 16384) ec7940_1121_1_187) (Nat.mul (nat_lit 262169) ec7940_1121_1_109) (ec7940_1121_1_387 p (ec7940_1121_1_245 p) ec7940_1121_1_187 (nat_lit 16384) (ec7940_1121_1_381 p ec7940_1121_1_33 (ec7940_1121_1_245 p) (ec7940_1121_1_290 p) (ec7940_1121_1_379 p))) (ec7940_1121_1_386 p ec7940_1121_1_41 ec7940_1121_1_109 (nat_lit 262169) (ec7940_1121_1_380 p (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456852)) (ec7940_1121_1_416 p))) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1121_1_385 p) ec7940_1121_1_225 ec7940_1121_1_283 Bool.true Bool.true (ec7940_1121_1_388 p (ec7940_1121_1_228 p) ec7940_1121_1_61 ec7940_1121_1_134 ec7940_1121_1_153 (ec7940_1121_1_380 p ec7940_1121_1_16 (ec7940_1121_1_228 p) ec7940_1121_1_143 (ec7940_1121_1_408 p)) (ec7940_1121_1_392 p (nat_lit 100) (ec7940_1121_1_419 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW (ec7940_1121_1_228 p) ec7940_1121_1_212 ec7940_1121_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec7940_1121_1_212 (ec7940_1121_1_228 p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec7940_1121_1_212 ec7940_1121_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1121_1_212 ec7940_1121_1_41 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1121_1_22))))) (ec7940_1121_1_388 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_1121_1_245 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1121_1_228 p) ec7940_1121_1_65) ec7940_1121_1_203 ec7940_1121_1_226 (ec7940_1121_1_386 p (ec7940_1121_1_245 p) ec7940_1121_1_197 (nat_lit 65536) (ec7940_1121_1_380 p ec7940_1121_1_33 (ec7940_1121_1_245 p) (ec7940_1121_1_290 p) (ec7940_1121_1_379 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1121_1_385 p) (ec7940_1121_1_228 p) ec7940_1121_1_65 ec7940_1121_1_158 ec7940_1121_1_130 (ec7940_1121_1_381 p ec7940_1121_1_16 (ec7940_1121_1_228 p) ec7940_1121_1_143 (ec7940_1121_1_408 p)) (ec7940_1121_1_392 p (nat_lit 1048576) (ec7940_1121_1_419 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec7940_1121_1_228 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1121_1_228 p) (ec7940_1121_1_229 p).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1121_1_373 p) ec7940_1121_1_244 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1121_1_373 p) (ec7940_1121_1_224 p) (ec7940_1121_1_245 p) ec7940_1121_1_174 ec7940_1121_1_128 (ec7940_1121_1_374 p ec7940_1121_1_26 (ec7940_1121_1_224 p) (ec7940_1121_1_296 p) (ec7940_1121_1_377 p)) (ec7940_1121_1_371 p ec7940_1121_1_5 (ec7940_1121_1_245 p) ec7940_1121_1_162 (ec7940_1121_1_406 p)) (ec7940_1121_1_229 p).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1121_1_369 p) ec7940_1121_1_282 Bool.true (nat_lit 16383) (ec7940_1121_1_375 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_1121_1_234 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1121_1_224 p) ec7940_1121_1_65) ec7940_1121_1_191 ec7940_1121_1_235 (ec7940_1121_1_378 p (ec7940_1121_1_234 p) ec7940_1121_1_163 (nat_lit 65536) (ec7940_1121_1_368 p ec7940_1121_1_12 (ec7940_1121_1_234 p) ec7940_1121_1_148 (ec7940_1121_1_405 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1121_1_369 p) (ec7940_1121_1_224 p) ec7940_1121_1_65 ec7940_1121_1_193 ec7940_1121_1_136 (ec7940_1121_1_366 p ec7940_1121_1_29 (ec7940_1121_1_224 p) (ec7940_1121_1_294 p) (ec7940_1121_1_367 p)) (ec7940_1121_1_391 p (nat_lit 1048576) (ec7940_1121_1_418 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec7940_1121_1_224 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec7940_1121_1_39 p) ec7940_1121_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1121_1_358 p) ec7940_1121_1_249 Bool.false (nat_lit 1073741823) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1121_1_358 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1121_1_81 p)) (ec7940_1121_1_234 p) ec7940_1121_1_189 ec7940_1121_1_184 (ec7940_1121_1_361 p (ec7940_1121_1_81 p) ec7940_1121_1_125 (nat_lit 8) (ec7940_1121_1_359 p ec7940_1121_1_6 (ec7940_1121_1_81 p) ec7940_1121_1_140 (ec7940_1121_1_401 p))) (ec7940_1121_1_356 p ec7940_1121_1_32 (ec7940_1121_1_234 p) (ec7940_1121_1_231 p) (ec7940_1121_1_357 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec7940_1121_1_39 p) ec7940_1121_1_28 ((by decide +kernel))).2.2.1)))))) (ec7940_1121_1_432 p)) (ec7940_1121_1_316 p ec7940_1121_1_202 ec7940_1121_1_259 Bool.true Bool.false (ec7940_1121_1_317 p ec7940_1121_1_137 Bool.true (nat_lit 25829866202879) (ec7940_1121_1_318 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1121_1_41 (nat_lit 0) ec7940_1121_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1121_1_310 p)) (ec7940_1121_1_411 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec7940_1121_1_317 p ec7940_1121_1_242 Bool.false (nat_lit 2199023255551) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1121_1_310 p) (ec7940_1121_1_76 p) (ec7940_1121_1_81 p) ec7940_1121_1_186 ec7940_1121_1_131 (ec7940_1121_1_311 p ec7940_1121_1_34 (ec7940_1121_1_76 p) (ec7940_1121_1_227 p) (ec7940_1121_1_309 p)) (ec7940_1121_1_312 p ec7940_1121_1_15 (ec7940_1121_1_81 p) ec7940_1121_1_123 (ec7940_1121_1_395 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1121_1_45 p) (ec7940_1121_1_39 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_1121_1_0 p) (ec7940_1121_1_17 p) (ec7940_1121_1_10 p).2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1121_1_62 (ec7940_1121_1_45 p) ec7940_1121_1_420 (ec7940_1121_1_170 p))))))) ((by decide +kernel))

private theorem ec7940_1147_1_1 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

private theorem ec7940_1147_1_25 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_1147_1_15) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_1147_1_15 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1147_1_15

private theorem ec7940_1147_1_34 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1147_1_23 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1147_1_23 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1147_1_23 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1147_1_23 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1147_1_23 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_23 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1147_1_23 p) → @LE.le Real Real.instLE (ec7940_1147_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1147_1_23 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec7940_1147_1_23 p)

private theorem ec7940_1147_1_48 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_1147_1_3 p)) (@Nat.cast Real Real.instNatCast (ec7940_1147_1_8 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_1147_1_3 p) (ec7940_1147_1_8 p) (ec7940_1147_1_1 p).2.1

private theorem ec7940_1147_1_49 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec7940_1147_1_17 p) ec7940_1147_1_20)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec7940_1147_1_17 p)) ec7940_1147_1_20) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec7940_1147_1_17 p) ec7940_1147_1_20

private theorem ec7940_1147_1_53 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec7940_1147_1_15) (@Nat.cast Real Real.instNatCast (ec7940_1147_1_3 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_1147_1_15 (ec7940_1147_1_3 p) (ec7940_1147_1_1 p).1

private theorem ec7940_1147_1_60 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1147_1_23 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1147_1_23 p) ec7940_1147_1_19)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1147_1_23 p) ec7940_1147_1_19)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1147_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_23 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1147_1_23 p) → @LE.le Real Real.instLE (ec7940_1147_1_23 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1147_1_23 p) ec7940_1147_1_19) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1147_1_34 p ec7940_1147_1_19 ((by decide +kernel))).2

private theorem ec7940_1147_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1147_1_37 p) ec7940_1147_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1147_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_37 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1147_1_37 p) → @LE.le Real Real.instLE (ec7940_1147_1_37 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1147_1_37 p) ec7940_1147_1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec7940_1147_1_37 p) ec7940_1147_1_20 ((by decide +kernel))).2.2

private theorem ec7940_1147_1_85 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec7940_1147_1_80 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1147_1_80 p))) (ec7940_1147_1_80 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1147_1_80 p)

private theorem ec7940_1147_1_87 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec7940_1147_1_80 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1147_1_85 p).1

private theorem ec7940_1147_1_109 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1147_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84

private theorem ec7940_1147_1_115 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1147_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84

private theorem ec7940_1147_1_118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84 ec7940_1147_1_21 ec7940_1147_1_84 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84

private theorem ec7940_1147_1_170 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84 ec7940_1147_1_5 ec7940_1147_1_46 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84 ec7940_1147_1_5 ec7940_1147_1_33 ec7940_1147_1_46 ec7940_1147_1_118

private theorem ec7940_1147_1_199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1147_1_57 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p)

private theorem ec7940_1147_1_200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) ec7940_1147_1_57 (ec7940_1147_1_195 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p)

private theorem ec7940_1147_1_201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p)

private theorem ec7940_1147_1_202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1147_1_57 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p)

private theorem ec7940_1147_1_203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_198 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_198 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_198 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1147_1_198 p)

private theorem ec7940_1147_1_204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_198 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_198 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_198 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1147_1_198 p)

private theorem ec7940_1147_1_205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_198 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_198 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1147_1_198 p)

private theorem ec7940_1147_1_208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_76 (ec7940_1147_1_206 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)

private theorem ec7940_1147_1_209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)

private theorem ec7940_1147_1_210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1147_1_76 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)

private theorem ec7940_1147_1_211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1147_1_76 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)

private theorem ec7940_1147_1_212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1147_1_207 p)

private theorem ec7940_1147_1_213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1147_1_207 p)

private theorem ec7940_1147_1_214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1147_1_207 p)

private theorem ec7940_1147_1_215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1147_1_207 p)

private theorem ec7940_1147_1_216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1147_1_207 p)

private theorem ec7940_1147_1_217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1147_1_207 p)

private theorem ec7940_1147_1_218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1147_1_207 p)

private theorem ec7940_1147_1_220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) ec7940_1147_1_72 ec7940_1147_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1147_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1147_1_72) (Nat.mul n ec7940_1147_1_106) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_218 p ec7940_1147_1_72 ec7940_1147_1_106

private theorem ec7940_1147_1_223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) ec7940_1147_1_55 (ec7940_1147_1_193 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_201 p ec7940_1147_1_55 (ec7940_1147_1_43 p) (ec7940_1147_1_193 p) (ec7940_1147_1_200 p)

private theorem ec7940_1147_1_224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_73 (ec7940_1147_1_194 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_73 (ec7940_1147_1_36 p) (ec7940_1147_1_194 p) (ec7940_1147_1_208 p)

private theorem ec7940_1147_1_225 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1147_1_33 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84 (Nat.add ec7940_1147_1_51 ec7940_1147_1_65) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1147_1_33 (nat_lit 0) (ec7940_1147_1_22 ec7940_1147_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1147_1_112) (ec7940_1147_1_115 ec7940_1147_1_5 ec7940_1147_1_33 ec7940_1147_1_46 ec7940_1147_1_118) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1147_1_112 ec7940_1147_1_51 ec7940_1147_1_65 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1147_1_112 ec7940_1147_1_38 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1147_1_112 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1147_1_24 (nat_lit 0) ec7940_1147_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1147_1_112) (ec7940_1147_1_109 (nat_lit 1) ec7940_1147_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1147_1_170) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1147_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_1147_1_24) ec7940_1147_1_33 ec7940_1147_1_40 ec7940_1147_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1147_1_112 ec7940_1147_1_24 ec7940_1147_1_31 (nat_lit 1000000) (ec7940_1147_1_115 (nat_lit 1) ec7940_1147_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1147_1_170)) (ec7940_1147_1_109 ec7940_1147_1_5 ec7940_1147_1_33 ec7940_1147_1_46 ec7940_1147_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1147_1_33 ec7940_1147_1_24 Bool.false (nat_lit 1000000) (nat_lit 0) ec7940_1147_1_25)))

private theorem ec7940_1147_1_226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1147_1_28 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1147_1_33 (ec7940_1147_1_28 p) ec7940_1147_1_225 (ec7940_1147_1_53 p)

private theorem ec7940_1147_1_227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) ec7940_1147_1_45 (ec7940_1147_1_190 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_201 p ec7940_1147_1_45 (ec7940_1147_1_101 p) (ec7940_1147_1_190 p) (ec7940_1147_1_223 p)

private theorem ec7940_1147_1_228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_67 (ec7940_1147_1_192 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_67 ec7940_1147_1_44 (ec7940_1147_1_192 p) (ec7940_1147_1_224 p)

private theorem ec7940_1147_1_229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) ec7940_1147_1_41 (ec7940_1147_1_182 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_201 p ec7940_1147_1_41 (ec7940_1147_1_80 p) (ec7940_1147_1_182 p) (ec7940_1147_1_227 p)

private theorem ec7940_1147_1_230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_61 (ec7940_1147_1_188 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_61 (ec7940_1147_1_90 p) (ec7940_1147_1_188 p) (ec7940_1147_1_228 p)

private theorem ec7940_1147_1_231 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) ec7940_1147_1_29 (ec7940_1147_1_178 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_201 p ec7940_1147_1_29 (ec7940_1147_1_95 p) (ec7940_1147_1_178 p) (ec7940_1147_1_229 p)

private theorem ec7940_1147_1_232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_56 (ec7940_1147_1_183 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_56 ec7940_1147_1_13 (ec7940_1147_1_183 p) (ec7940_1147_1_230 p)

private theorem ec7940_1147_1_233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) ec7940_1147_1_18 (ec7940_1147_1_156 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_201 p ec7940_1147_1_18 (ec7940_1147_1_79 p) (ec7940_1147_1_156 p) (ec7940_1147_1_231 p)

private theorem ec7940_1147_1_234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) ec7940_1147_1_9 (ec7940_1147_1_108 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_201 p ec7940_1147_1_9 (ec7940_1147_1_123 p) (ec7940_1147_1_108 p) (ec7940_1147_1_233 p)

private theorem ec7940_1147_1_235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_54 (ec7940_1147_1_176 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_54 (ec7940_1147_1_91 p) (ec7940_1147_1_176 p) (ec7940_1147_1_232 p)

private theorem ec7940_1147_1_236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)) (ec7940_1147_1_35 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1147_1_76 ec7940_1147_1_47) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_210 p ec7940_1147_1_47 (ec7940_1147_1_35 p) ec7940_1147_1_162 (ec7940_1147_1_235 p)

private theorem ec7940_1147_1_237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_47 ec7940_1147_1_162 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_47 (ec7940_1147_1_35 p) ec7940_1147_1_162 (ec7940_1147_1_235 p)

private theorem ec7940_1147_1_238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_39 ec7940_1147_1_151 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_39 ec7940_1147_1_11 ec7940_1147_1_151 (ec7940_1147_1_237 p)

private theorem ec7940_1147_1_239 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_32 ec7940_1147_1_145 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_32 ec7940_1147_1_10 ec7940_1147_1_145 (ec7940_1147_1_238 p)

private theorem ec7940_1147_1_240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1147_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1147_1_76 ec7940_1147_1_14) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_211 p ec7940_1147_1_14 ec7940_1147_1_72 ec7940_1147_1_70 (ec7940_1147_1_239 p)

private theorem ec7940_1147_1_241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_14 ec7940_1147_1_70 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_14 ec7940_1147_1_72 ec7940_1147_1_70 (ec7940_1147_1_239 p)

private theorem ec7940_1147_1_242 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)) ec7940_1147_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1147_1_76 ec7940_1147_1_14) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_210 p ec7940_1147_1_14 ec7940_1147_1_72 ec7940_1147_1_70 (ec7940_1147_1_239 p)

private theorem ec7940_1147_1_243 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) ec7940_1147_1_7 ec7940_1147_1_50 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_209 p ec7940_1147_1_7 ec7940_1147_1_12 ec7940_1147_1_50 (ec7940_1147_1_241 p)

private theorem ec7940_1147_1_244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.mul (Nat.succ (nat_lit 1258)) ec7940_1147_1_148) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_212 p ec7940_1147_1_148 Bool.true (nat_lit 1258) (ec7940_1147_1_213 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1147_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1147_1_72) ec7940_1147_1_100 ec7940_1147_1_116 (ec7940_1147_1_215 p ec7940_1147_1_24 ec7940_1147_1_92 (nat_lit 69) (ec7940_1147_1_211 p (nat_lit 1) ec7940_1147_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1331084)) (ec7940_1147_1_243 p))) (ec7940_1147_1_220 p (nat_lit 100) (ec7940_1147_1_242 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)

private theorem ec7940_1147_1_245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_198 p) (Nat.add ec7940_1147_1_137 ec7940_1147_1_146) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_204 p ec7940_1147_1_137 ec7940_1147_1_146 Bool.false Bool.false (ec7940_1147_1_205 p ec7940_1147_1_131 Bool.false (nat_lit 1) (ec7940_1147_1_203 p (ec7940_1147_1_94 p) (ec7940_1147_1_79 p) ec7940_1147_1_62 ec7940_1147_1_71 (ec7940_1147_1_199 p (nat_lit 1) (ec7940_1147_1_94 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec7940_1147_1_234 p)) (ec7940_1147_1_202 p ec7940_1147_1_18 (ec7940_1147_1_79 p) (ec7940_1147_1_156 p) (ec7940_1147_1_231 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1147_1_79 p)).2)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1147_1_198 p) (ec7940_1147_1_80 p) (ec7940_1147_1_95 p) ec7940_1147_1_89 ec7940_1147_1_77 (ec7940_1147_1_199 p ec7940_1147_1_41 (ec7940_1147_1_80 p) (ec7940_1147_1_182 p) (ec7940_1147_1_227 p)) (ec7940_1147_1_202 p ec7940_1147_1_29 (ec7940_1147_1_95 p) (ec7940_1147_1_178 p) (ec7940_1147_1_229 p)) (ec7940_1147_1_85 p).2)

private theorem ec7940_1147_1_246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1147_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1147_1_26 ec7940_1147_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_154 ec7940_1147_1_97) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_216 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1147_1_26 ec7940_1147_1_11) ec7940_1147_1_12 ec7940_1147_1_154 ec7940_1147_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1147_1_207 p) ec7940_1147_1_26 ec7940_1147_1_11 ec7940_1147_1_120 ec7940_1147_1_121 (ec7940_1147_1_215 p ec7940_1147_1_10 ec7940_1147_1_110 (nat_lit 6) (ec7940_1147_1_211 p ec7940_1147_1_32 ec7940_1147_1_10 ec7940_1147_1_145 (ec7940_1147_1_238 p))) (ec7940_1147_1_211 p ec7940_1147_1_39 ec7940_1147_1_11 ec7940_1147_1_151 (ec7940_1147_1_237 p))) (ec7940_1147_1_210 p ec7940_1147_1_7 ec7940_1147_1_12 ec7940_1147_1_50 (ec7940_1147_1_241 p))

private theorem ec7940_1147_1_247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_154 ec7940_1147_1_97) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_246 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec7940_1147_1_248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_168 ec7940_1147_1_159) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_214 p ec7940_1147_1_168 ec7940_1147_1_159 Bool.false Bool.false (ec7940_1147_1_212 p ec7940_1147_1_166 Bool.false (nat_lit 1599) (ec7940_1147_1_216 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1147_1_35 p)) (ec7940_1147_1_90 p) ec7940_1147_1_126 ec7940_1147_1_135 (ec7940_1147_1_215 p (ec7940_1147_1_35 p) ec7940_1147_1_124 (nat_lit 8) (ec7940_1147_1_211 p ec7940_1147_1_47 (ec7940_1147_1_35 p) ec7940_1147_1_162 (ec7940_1147_1_235 p))) (ec7940_1147_1_210 p ec7940_1147_1_61 (ec7940_1147_1_90 p) (ec7940_1147_1_188 p) (ec7940_1147_1_228 p)) (ec7940_1147_1_60 p).2.1)) (ec7940_1147_1_212 p ec7940_1147_1_157 Bool.false (nat_lit 6399) (ec7940_1147_1_216 p ec7940_1147_1_12 ec7940_1147_1_44 ec7940_1147_1_99 ec7940_1147_1_140 (ec7940_1147_1_211 p ec7940_1147_1_7 ec7940_1147_1_12 ec7940_1147_1_50 (ec7940_1147_1_241 p)) (ec7940_1147_1_210 p ec7940_1147_1_67 ec7940_1147_1_44 (ec7940_1147_1_192 p) (ec7940_1147_1_224 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec7940_1147_1_33 Bool.false (nat_lit 1000000) (nat_lit 1) ec7940_1147_1_25)))

private theorem ec7940_1147_1_249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_1147_1_175) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_212 p ec7940_1147_1_175 Bool.false (nat_lit 6399) (ec7940_1147_1_247 p)

private theorem ec7940_1147_1_250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) ec7940_1147_1_184 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_177 ec7940_1147_1_184) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_214 p ec7940_1147_1_177 ec7940_1147_1_184 Bool.false Bool.false (ec7940_1147_1_249 p)

private theorem ec7940_1147_1_251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_153 ec7940_1147_1_164) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_214 p ec7940_1147_1_153 ec7940_1147_1_164 Bool.false Bool.false (ec7940_1147_1_212 p ec7940_1147_1_150 Bool.false (nat_lit 38399) (ec7940_1147_1_216 p ec7940_1147_1_72 ec7940_1147_1_10 ec7940_1147_1_104 ec7940_1147_1_111 (ec7940_1147_1_240 p) (ec7940_1147_1_210 p ec7940_1147_1_32 ec7940_1147_1_10 ec7940_1147_1_145 (ec7940_1147_1_238 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec7940_1147_1_212 p ec7940_1147_1_161 Bool.false (nat_lit 6399) (ec7940_1147_1_216 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1147_1_13) ec7940_1147_1_11 ec7940_1147_1_136 ec7940_1147_1_122 (ec7940_1147_1_215 p ec7940_1147_1_13 ec7940_1147_1_132 (nat_lit 6) (ec7940_1147_1_211 p ec7940_1147_1_56 ec7940_1147_1_13 (ec7940_1147_1_183 p) (ec7940_1147_1_230 p))) (ec7940_1147_1_210 p ec7940_1147_1_39 ec7940_1147_1_11 ec7940_1147_1_151 (ec7940_1147_1_237 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))))

private theorem ec7940_1147_1_252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_107 ec7940_1147_1_152) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_214 p ec7940_1147_1_107 ec7940_1147_1_152 Bool.true Bool.true (ec7940_1147_1_212 p ec7940_1147_1_96 Bool.true (nat_lit 86870) (ec7940_1147_1_213 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1147_1_24 (nat_lit 0) ec7940_1147_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1147_1_207 p)) (ec7940_1147_1_210 p (nat_lit 1) ec7940_1147_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1331084)) (ec7940_1147_1_243 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec7940_1147_1_244 p)

private theorem ec7940_1147_1_253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_165 ec7940_1147_1_187) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_214 p ec7940_1147_1_165 ec7940_1147_1_187 Bool.false Bool.false (ec7940_1147_1_212 p ec7940_1147_1_160 Bool.false (nat_lit 1599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1147_1_207 p) (ec7940_1147_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1147_1_35 p)) ec7940_1147_1_127 ec7940_1147_1_128 (ec7940_1147_1_211 p ec7940_1147_1_54 (ec7940_1147_1_91 p) (ec7940_1147_1_176 p) (ec7940_1147_1_232 p)) (ec7940_1147_1_218 p (ec7940_1147_1_35 p) ec7940_1147_1_125 (nat_lit 4) (ec7940_1147_1_236 p)) (ec7940_1147_1_34 p ec7940_1147_1_16 ((by decide +kernel))).2.2.1)) (ec7940_1147_1_248 p)

private theorem ec7940_1147_1_254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_163 ec7940_1147_1_174) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_214 p ec7940_1147_1_163 ec7940_1147_1_174 Bool.false Bool.true (ec7940_1147_1_212 p ec7940_1147_1_158 Bool.false (nat_lit 149) (ec7940_1147_1_217 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1147_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1147_1_13) ec7940_1147_1_113 ec7940_1147_1_133 (ec7940_1147_1_215 p ec7940_1147_1_72 ec7940_1147_1_104 (nat_lit 594) (ec7940_1147_1_240 p)) (ec7940_1147_1_218 p ec7940_1147_1_13 ec7940_1147_1_130 (nat_lit 256) (ec7940_1147_1_210 p ec7940_1147_1_56 ec7940_1147_1_13 (ec7940_1147_1_183 p) (ec7940_1147_1_230 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)) (ec7940_1147_1_252 p)

private theorem ec7940_1147_1_255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) ec7940_1147_1_196 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_189 ec7940_1147_1_196) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_214 p ec7940_1147_1_189 ec7940_1147_1_196 Bool.true Bool.false (ec7940_1147_1_254 p)

private theorem ec7940_1147_1_256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_177 ec7940_1147_1_184) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_250 p (ec7940_1147_1_251 p)

private theorem ec7940_1147_1_257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) ec7940_1147_1_219 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_197 ec7940_1147_1_219) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_214 p ec7940_1147_1_197 ec7940_1147_1_219 Bool.false Bool.false (ec7940_1147_1_256 p)

private theorem ec7940_1147_1_258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_189 ec7940_1147_1_196) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_255 p (ec7940_1147_1_253 p)

private theorem ec7940_1147_1_259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) ec7940_1147_1_222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1147_1_207 p) (Nat.add ec7940_1147_1_221 ec7940_1147_1_222) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_214 p ec7940_1147_1_221 ec7940_1147_1_222 Bool.true Bool.false (ec7940_1147_1_258 p)

private theorem ec7940_1147_1_260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1147_1_119 p) (ec7940_1147_1_81 p)) → @LT.lt Real Real.instLT (ec7940_1147_1_81 p) (ec7940_1147_1_119 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1147_1_119 p) (ec7940_1147_1_81 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec7940_1147_1_119 p) (ec7940_1147_1_81 p) h

private theorem ec7940_1147_1_261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1147_1_119 p) (ec7940_1147_1_81 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1147_1_119 p) (ec7940_1147_1_81 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p) (Nat.add ec7940_1147_1_221 ec7940_1147_1_222) (ec7940_1147_1_259 p (ec7940_1147_1_257 p (ec7940_1147_1_214 p ec7940_1147_1_173 ec7940_1147_1_191 Bool.false Bool.false (ec7940_1147_1_212 p ec7940_1147_1_171 Bool.false (nat_lit 6399) (ec7940_1147_1_217 p ec7940_1147_1_44 (ec7940_1147_1_36 p) ec7940_1147_1_139 ec7940_1147_1_141 (ec7940_1147_1_211 p ec7940_1147_1_67 ec7940_1147_1_44 (ec7940_1147_1_192 p) (ec7940_1147_1_224 p)) (ec7940_1147_1_210 p ec7940_1147_1_73 (ec7940_1147_1_36 p) (ec7940_1147_1_194 p) (ec7940_1147_1_208 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec7940_1147_1_33 (ec7940_1147_1_28 p) (ec7940_1147_1_53 p) ec7940_1147_1_225))) (ec7940_1147_1_214 p ec7940_1147_1_169 ec7940_1147_1_181 Bool.false Bool.false (ec7940_1147_1_212 p ec7940_1147_1_167 Bool.false (nat_lit 6399) (ec7940_1147_1_217 p (ec7940_1147_1_36 p) (ec7940_1147_1_35 p) ec7940_1147_1_142 ec7940_1147_1_125 (ec7940_1147_1_211 p ec7940_1147_1_73 (ec7940_1147_1_36 p) (ec7940_1147_1_194 p) (ec7940_1147_1_208 p)) (ec7940_1147_1_236 p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1147_1_28 p) (ec7940_1147_1_23 p) (ec7940_1147_1_48 p) (ec7940_1147_1_226 p)))) (ec7940_1147_1_212 p ec7940_1147_1_180 Bool.false (nat_lit 1599) (ec7940_1147_1_217 p (ec7940_1147_1_90 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1147_1_91 p) ec7940_1147_1_75) ec7940_1147_1_134 ec7940_1147_1_155 (ec7940_1147_1_211 p ec7940_1147_1_61 (ec7940_1147_1_90 p) (ec7940_1147_1_188 p) (ec7940_1147_1_228 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1147_1_207 p) (ec7940_1147_1_91 p) ec7940_1147_1_75 ec7940_1147_1_129 ec7940_1147_1_114 (ec7940_1147_1_210 p ec7940_1147_1_54 (ec7940_1147_1_91 p) (ec7940_1147_1_176 p) (ec7940_1147_1_232 p)) (ec7940_1147_1_220 p (nat_lit 1) (ec7940_1147_1_242 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec7940_1147_1_80 p) (ec7940_1147_1_79 p) ((ec7940_1147_1_60 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1147_1_28 p) (ec7940_1147_1_23 p) (ec7940_1147_1_226 p) (ec7940_1147_1_48 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p) (Nat.add ec7940_1147_1_185 ec7940_1147_1_186) (ec7940_1147_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1147_1_79 p)) (ec7940_1147_1_58 ec7940_1147_1_41) (Nat.mul (nat_lit 2) ec7940_1147_1_74) (ec7940_1147_1_202 p ec7940_1147_1_41 (ec7940_1147_1_80 p) (ec7940_1147_1_182 p) (ec7940_1147_1_227 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1147_1_198 p) (ec7940_1147_1_79 p) ec7940_1147_1_74 (nat_lit 2) (ec7940_1147_1_199 p ec7940_1147_1_18 (ec7940_1147_1_79 p) (ec7940_1147_1_156 p) (ec7940_1147_1_231 p))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec7940_1147_1_204 p ec7940_1147_1_185 ec7940_1147_1_186 Bool.false Bool.true (ec7940_1147_1_204 p ec7940_1147_1_147 ec7940_1147_1_172 Bool.false Bool.false (ec7940_1147_1_205 p ec7940_1147_1_143 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1147_1_198 p) (ec7940_1147_1_43 p) (ec7940_1147_1_94 p) ec7940_1147_1_105 ec7940_1147_1_63 (ec7940_1147_1_199 p ec7940_1147_1_55 (ec7940_1147_1_43 p) (ec7940_1147_1_193 p) (ec7940_1147_1_200 p)) (ec7940_1147_1_202 p (nat_lit 1) (ec7940_1147_1_94 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec7940_1147_1_234 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1147_1_37 p) (ec7940_1147_1_86 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.cells p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_1147_1_37 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1147_1_37 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec7940_1147_1_88 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec7940_1147_1_69 p).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1147_1_17 p)).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1147_1_119 p) (ec7940_1147_1_88 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1147_1_81 p) (ec7940_1147_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1147_1_81 p) (ec7940_1147_1_87 p)) (ec7940_1147_1_260 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1147_1_119 p) (ec7940_1147_1_88 p) (ec7940_1147_1_49 p)))))))) (ec7940_1147_1_245 p)) (ec7940_1147_1_204 p ec7940_1147_1_144 ec7940_1147_1_179 Bool.false Bool.true (ec7940_1147_1_203 p (ec7940_1147_1_123 p) (ec7940_1147_1_101 p) ec7940_1147_1_68 ec7940_1147_1_102 (ec7940_1147_1_199 p ec7940_1147_1_9 (ec7940_1147_1_123 p) (ec7940_1147_1_108 p) (ec7940_1147_1_233 p)) (ec7940_1147_1_202 p ec7940_1147_1_45 (ec7940_1147_1_101 p) (ec7940_1147_1_190 p) (ec7940_1147_1_223 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1147_1_119 p) (ec7940_1147_1_88 p) (ec7940_1147_1_49 p))) (ec7940_1147_1_204 p ec7940_1147_1_149 ec7940_1147_1_138 Bool.false Bool.true (ec7940_1147_1_203 p (ec7940_1147_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1147_1_43 p)) ec7940_1147_1_98 ec7940_1147_1_117 (ec7940_1147_1_199 p ec7940_1147_1_45 (ec7940_1147_1_101 p) (ec7940_1147_1_190 p) (ec7940_1147_1_223 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1147_1_198 p) (ec7940_1147_1_43 p) ec7940_1147_1_103 (nat_lit 2) (ec7940_1147_1_202 p ec7940_1147_1_55 (ec7940_1147_1_43 p) (ec7940_1147_1_193 p) (ec7940_1147_1_200 p))) (ec7940_1147_1_69 p).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1147_1_198 p) (ec7940_1147_1_95 p) (ec7940_1147_1_123 p) ec7940_1147_1_78 ec7940_1147_1_66 (ec7940_1147_1_199 p ec7940_1147_1_29 (ec7940_1147_1_95 p) (ec7940_1147_1_178 p) (ec7940_1147_1_229 p)) (ec7940_1147_1_202 p ec7940_1147_1_9 (ec7940_1147_1_123 p) (ec7940_1147_1_108 p) (ec7940_1147_1_233 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec7940_1147_1_81 p) (ec7940_1147_1_119 p) (ec7940_1147_1_260 p h) (ec7940_1147_1_87 p)))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem base_bound : (p.base : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 8) := by
  unfold Setup.base
  simp only [Nat.cast_max]
  apply max_le
  · apply max_le
    · exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) ec7940_1121_1_212 (ec7940_1121_1_228 p)) (ec7940_1121_1_433 p))
    · exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1147_1_119 p) (ec7940_1147_1_81 p)) (ec7940_1147_1_261 p))
  · exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1180_1_950 p) (ec7940_1180_1_489 p)) (ec7940_1180_1_1508_q846 p))

private theorem ec7940_1335_1_21 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

private theorem ec7940_1335_1_47 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec7940_1335_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_1335_1_39) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_1335_1_39 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1335_1_39

private theorem ec7940_1335_1_64 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec7940_1335_1_47 (nat_lit 0)

private theorem ec7940_1335_1_86 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) n)) (@LT.lt Real Real.instLT (ec7940_1335_1_63 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) n)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec7940_1335_1_63 p)

private theorem ec7940_1335_1_108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_63 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_63 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_63 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_63 p) → @LE.le Real Real.instLE (ec7940_1335_1_63 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec7940_1335_1_63 p)

private theorem ec7940_1335_1_113 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec7940_1335_1_135 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1335_1_85), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 s ec7940_1335_1_85 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec7940_1335_1_85

private theorem ec7940_1335_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1335_1_88) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec7940_1335_1_88

private theorem ec7940_1335_1_148 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1335_1_85) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1335_1_85 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec7940_1335_1_85

private theorem ec7940_1335_1_155 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1335_1_88), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 s ec7940_1335_1_88 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec7940_1335_1_88

private theorem ec7940_1335_1_157 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1335_1_85) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec7940_1335_1_85

private theorem ec7940_1335_1_160 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1335_1_88) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec7940_1335_1_88 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec7940_1335_1_88

private theorem ec7940_1335_1_161 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1335_1_85) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1335_1_85 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec7940_1335_1_85

private theorem ec7940_1335_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1335_1_88) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec7940_1335_1_88

private theorem ec7940_1335_1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1335_1_88) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec7940_1335_1_88

private theorem ec7940_1335_1_176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec7940_1335_1_0 p) ec7940_1335_1_36)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec7940_1335_1_0 p)) ec7940_1335_1_36) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec7940_1335_1_0 p) ec7940_1335_1_36

private theorem ec7940_1335_1_192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_1335_1_6 p)) (@Nat.cast Real Real.instNatCast (ec7940_1335_1_0 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_1335_1_6 p) (ec7940_1335_1_0 p) (ec7940_1335_1_21 p).2.1

private theorem ec7940_1335_1_244 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec7940_1335_1_245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec7940_1335_1_39) (@Nat.cast Real Real.instNatCast (ec7940_1335_1_6 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_1335_1_39 (ec7940_1335_1_6 p) (ec7940_1335_1_21 p).1

private theorem ec7940_1335_1_246 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_1335_1_295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_63 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) ec7940_1335_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) ec7940_1335_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1335_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_63 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_63 p) → @LE.le Real Real.instLE (ec7940_1335_1_63 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) ec7940_1335_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1335_1_108 p ec7940_1335_1_36 ((by decide +kernel))).2

private theorem ec7940_1335_1_296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_63 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) ec7940_1335_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) ec7940_1335_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1335_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_63 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_63 p) → @LE.le Real Real.instLE (ec7940_1335_1_63 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) ec7940_1335_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1335_1_108 p ec7940_1335_1_30 ((by decide +kernel))).2

private theorem ec7940_1335_1_303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_63 p) ec7940_1335_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1335_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_63 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1335_1_295 p).2.1

private theorem ec7940_1335_1_310 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1335_1_101) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec7940_1335_1_101 Bool.false (nat_lit 1000000) (nat_lit 1) ec7940_1335_1_62

private theorem ec7940_1335_1_335 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec7940_1335_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 13) ec7940_1335_1_60)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1335_1_116 ec7940_1335_1_60 Bool.false (nat_lit 13) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1335_1_43)

private theorem ec7940_1335_1_337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec7940_1335_1_326 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1335_1_326 p))) (ec7940_1335_1_326 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1335_1_326 p)

private theorem ec7940_1335_1_342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1335_1_326 p))) (ec7940_1335_1_326 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1335_1_337 p).2

private theorem ec7940_1335_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_1335_1_55 (ec7940_1335_1_313 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec7940_1335_1_55) (@Nat.cast Real Real.instNatCast (ec7940_1335_1_313 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_1335_1_55 (ec7940_1335_1_313 p)

private theorem ec7940_1335_1_387 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341 ec7940_1335_1_41 ec7940_1335_1_341 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341

private theorem ec7940_1335_1_388 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341

private theorem ec7940_1335_1_390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339

private theorem ec7940_1335_1_391 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340

private theorem ec7940_1335_1_394 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340

private theorem ec7940_1335_1_396 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341

private theorem ec7940_1335_1_398 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339 ec7940_1335_1_32 ec7940_1335_1_339 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339

private theorem ec7940_1335_1_400 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340 ec7940_1335_1_44 ec7940_1335_1_340 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340

private theorem ec7940_1335_1_401 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339

private theorem ec7940_1335_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec7940_1335_1_404 p) ec7940_1335_1_43)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec7940_1335_1_404 p)) (@Nat.cast Real Real.instNatCast ec7940_1335_1_43)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec7940_1335_1_404 p) ec7940_1335_1_43

private theorem ec7940_1335_1_430 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402

private theorem ec7940_1335_1_433 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402

private theorem ec7940_1335_1_434 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402

private theorem ec7940_1335_1_436 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402 ec7940_1335_1_87 ec7940_1335_1_402 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402

private theorem ec7940_1335_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_1335_1_128 (ec7940_1335_1_327 p)) (ec7940_1335_1_327 p) Bool.false (nat_lit 7) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_1335_1_128 (ec7940_1335_1_327 p) Bool.false (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1335_1_55)

private theorem ec7940_1335_1_441 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_431 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1335_1_431

private theorem ec7940_1335_1_443 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_431 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_431 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1335_1_431

private theorem ec7940_1335_1_444 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1335_1_431

private theorem ec7940_1335_1_456 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 ec7940_1335_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 ec7940_1335_1_415) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_88 d) :=
  ec7940_1335_1_140 ec7940_1335_1_415

private theorem ec7940_1335_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 ec7940_1335_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 ec7940_1335_1_415 d t :=
  ec7940_1335_1_172 ec7940_1335_1_415

private theorem ec7940_1335_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 ec7940_1335_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 ec7940_1335_1_415) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_88 d) :=
  ec7940_1335_1_175 ec7940_1335_1_415

private theorem ec7940_1335_1_459 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 ec7940_1335_1_415 ec7940_1335_1_88 ec7940_1335_1_415 :=
  ec7940_1335_1_155 ec7940_1335_1_415

private theorem ec7940_1335_1_463 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_455 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1335_1_455

private theorem ec7940_1335_1_465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1335_1_455

private theorem ec7940_1335_1_466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_422 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_88 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_175 (ec7940_1335_1_422 p)

private theorem ec7940_1335_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_422 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_172 (ec7940_1335_1_422 p)

private theorem ec7940_1335_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_422 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_88 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_140 (ec7940_1335_1_422 p)

private theorem ec7940_1335_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_422 p) ec7940_1335_1_88 (ec7940_1335_1_422 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_155 (ec7940_1335_1_422 p)

private theorem ec7940_1335_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1335_1_470 p)

private theorem ec7940_1335_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_470 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_470 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1335_1_470 p)

private theorem ec7940_1335_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_438 p) ec7940_1335_1_88 (ec7940_1335_1_438 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_155 (ec7940_1335_1_438 p)

private theorem ec7940_1335_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_438 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_88 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_175 (ec7940_1335_1_438 p)

private theorem ec7940_1335_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_438 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_88 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_140 (ec7940_1335_1_438 p)

private theorem ec7940_1335_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_438 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_172 (ec7940_1335_1_438 p)

private theorem ec7940_1335_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_485 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_485 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1335_1_485 p)

private theorem ec7940_1335_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_485 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_485 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1335_1_485 p)

private theorem ec7940_1335_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1335_1_35 p) (ec7940_1335_1_449 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec7940_1335_1_449 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_35 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec7940_1335_1_35 p) (ec7940_1335_1_449 p)).2.2.1

private theorem ec7940_1335_1_503 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_166 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448

private theorem ec7940_1335_1_505 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448

private theorem ec7940_1335_1_508 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448 ec7940_1335_1_166 ec7940_1335_1_448 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448

private theorem ec7940_1335_1_509 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_166 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448

private theorem ec7940_1335_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1335_1_333 p) (ec7940_1335_1_327 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1335_1_327 p) (ec7940_1335_1_333 p) (ec7940_1335_1_176 p)

private theorem ec7940_1335_1_513 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_510 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_510 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1335_1_510

private theorem ec7940_1335_1_514 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_510 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1335_1_510

private theorem ec7940_1335_1_515 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1335_1_510

private theorem ec7940_1335_1_516 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_510 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_510 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_510 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1335_1_510

private theorem ec7940_1335_1_517 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_510 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_510 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1335_1_510

private theorem ec7940_1335_1_522 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468 ec7940_1335_1_96 ec7940_1335_1_468 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468

private theorem ec7940_1335_1_523 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471

private theorem ec7940_1335_1_525 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468

private theorem ec7940_1335_1_526 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471

private theorem ec7940_1335_1_527 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468

private theorem ec7940_1335_1_528 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471

private theorem ec7940_1335_1_529 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471 ec7940_1335_1_83 ec7940_1335_1_471 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471

private theorem ec7940_1335_1_530 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468

private theorem ec7940_1335_1_531 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_521 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_521 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1335_1_521

private theorem ec7940_1335_1_532 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1335_1_519

private theorem ec7940_1335_1_533 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1335_1_521

private theorem ec7940_1335_1_534 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_519 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1335_1_519

private theorem ec7940_1335_1_535 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_521 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1335_1_521

private theorem ec7940_1335_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_460 p) → @LE.le Real Real.instLE (ec7940_1335_1_77 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1335_1_460 p) (ec7940_1335_1_77 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1335_1_460 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_77 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1335_1_460 p) (ec7940_1335_1_77 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1335_1_460 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1335_1_77 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1335_1_460 p) (ec7940_1335_1_77 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_460 p) → @LE.le Real Real.instLE (ec7940_1335_1_460 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1335_1_460 p) (ec7940_1335_1_77 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1335_1_77 p) → @LE.le Real Real.instLE (ec7940_1335_1_77 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1335_1_460 p) (ec7940_1335_1_77 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1335_1_460 p) (ec7940_1335_1_77 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1335_1_460 p) (ec7940_1335_1_77 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_460 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_77 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1335_1_460 p) (ec7940_1335_1_77 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1335_1_460 p) (ec7940_1335_1_77 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_460 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_77 p))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1335_1_460 p) (ec7940_1335_1_77 p)).2.2.2.2.2

private theorem ec7940_1335_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_97 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p)

private theorem ec7940_1335_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p)

private theorem ec7940_1335_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p) ec7940_1335_1_97 (ec7940_1335_1_518 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p)

private theorem ec7940_1335_1_558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_97 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p)

private theorem ec7940_1335_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_552 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_552 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1335_1_552 p)

private theorem ec7940_1335_1_560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_552 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_552 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1335_1_552 p)

private theorem ec7940_1335_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_552 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_552 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1335_1_552 p)

private theorem ec7940_1335_1_578 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_60) ec7940_1335_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1335_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1335_1_60)) (Nat.mul n ec7940_1335_1_216) :=
  ec7940_1335_1_515 ec7940_1335_1_60 ec7940_1335_1_216

private theorem ec7940_1335_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p) ec7940_1335_1_80 (ec7940_1335_1_563 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p)

private theorem ec7940_1335_1_581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_80 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p)

private theorem ec7940_1335_1_583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_80 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p)

private theorem ec7940_1335_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088264) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p)

private theorem ec7940_1335_1_587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_584 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_584 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_584 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1335_1_584 p)

private theorem ec7940_1335_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_584 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_584 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_584 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_584 p)

private theorem ec7940_1335_1_591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p) ec7940_1335_1_93 (ec7940_1335_1_573 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p)

private theorem ec7940_1335_1_592 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956039680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956039680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956039680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p)

private theorem ec7940_1335_1_594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956039680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956039680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956039680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_93 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p)

private theorem ec7940_1335_1_595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956039680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956039680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956039680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_93 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p)

private theorem ec7940_1335_1_596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1335_1_593 p)

private theorem ec7940_1335_1_597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_593 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_593 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1335_1_593 p)

private theorem ec7940_1335_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_593 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_593 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1335_1_593 p)

private theorem ec7940_1335_1_600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_593 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1335_1_593 p)

private theorem ec7940_1335_1_602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_85 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_148 (ec7940_1335_1_577 p)

private theorem ec7940_1335_1_603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_85 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_161 (ec7940_1335_1_577 p)

private theorem ec7940_1335_1_604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p) ec7940_1335_1_85 (ec7940_1335_1_577 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_135 (ec7940_1335_1_577 p)

private theorem ec7940_1335_1_605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_157 (ec7940_1335_1_577 p)

private theorem ec7940_1335_1_606 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341 ec7940_1335_1_2 ec7940_1335_1_205 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341 ec7940_1335_1_2 ec7940_1335_1_101 ec7940_1335_1_205 ec7940_1335_1_387

private theorem ec7940_1335_1_608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340 ec7940_1335_1_5 ec7940_1335_1_201 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340 ec7940_1335_1_5 ec7940_1335_1_126 ec7940_1335_1_201 ec7940_1335_1_400

private theorem ec7940_1335_1_609 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339 ec7940_1335_1_9 ec7940_1335_1_217 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339 ec7940_1335_1_9 ec7940_1335_1_116 ec7940_1335_1_217 ec7940_1335_1_398

private theorem ec7940_1335_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088288) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p)

private theorem ec7940_1335_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_90 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p)

private theorem ec7940_1335_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p) ec7940_1335_1_90 (ec7940_1335_1_607 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p)

private theorem ec7940_1335_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_90 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p)

private theorem ec7940_1335_1_617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_615 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_615 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1335_1_615 p)

private theorem ec7940_1335_1_619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_593 p) ec7940_1335_1_60 ec7940_1335_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1335_1_60) (Nat.mul n ec7940_1335_1_152) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_600 p ec7940_1335_1_60 ec7940_1335_1_152

private theorem ec7940_1335_1_630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402 ec7940_1335_1_34 ec7940_1335_1_311 :=
  ec7940_1335_1_434 ec7940_1335_1_34 ec7940_1335_1_29 ec7940_1335_1_311 ec7940_1335_1_436

private theorem ec7940_1335_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_157 (ec7940_1335_1_626 p)

private theorem ec7940_1335_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p)

private theorem ec7940_1335_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_89 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p)

private theorem ec7940_1335_1_642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_85 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_161 (ec7940_1335_1_626 p)

private theorem ec7940_1335_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p) ec7940_1335_1_85 (ec7940_1335_1_626 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_135 (ec7940_1335_1_626 p)

private theorem ec7940_1335_1_644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_89 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p)

private theorem ec7940_1335_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p) ec7940_1335_1_89 (ec7940_1335_1_627 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p)

private theorem ec7940_1335_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_85 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_148 (ec7940_1335_1_626 p)

private theorem ec7940_1335_1_649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_645 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_645 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_645 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_645 p)

private theorem ec7940_1335_1_651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1335_1_645 p)

private theorem ec7940_1335_1_656 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 ec7940_1335_1_415 ec7940_1335_1_48 ec7940_1335_1_357 :=
  ec7940_1335_1_457 ec7940_1335_1_48 ec7940_1335_1_26 ec7940_1335_1_357 ec7940_1335_1_459

private theorem ec7940_1335_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_422 p) ec7940_1335_1_48 (ec7940_1335_1_334 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_467 p ec7940_1335_1_48 (ec7940_1335_1_106 p) (ec7940_1335_1_334 p) (ec7940_1335_1_473 p)

private theorem ec7940_1335_1_665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_438 p) ec7940_1335_1_48 ec7940_1335_1_357 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_489 p ec7940_1335_1_48 (ec7940_1335_1_103 p) ec7940_1335_1_357 (ec7940_1335_1_486 p)

private theorem ec7940_1335_1_673 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448 ec7940_1335_1_94 ec7940_1335_1_393 :=
  ec7940_1335_1_505 ec7940_1335_1_94 ec7940_1335_1_26 ec7940_1335_1_393 ec7940_1335_1_508

private theorem ec7940_1335_1_674 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468 ec7940_1335_1_45 ec7940_1335_1_418 :=
  ec7940_1335_1_527 ec7940_1335_1_45 ec7940_1335_1_29 ec7940_1335_1_418 ec7940_1335_1_522

private theorem ec7940_1335_1_675 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471 ec7940_1335_1_46 ec7940_1335_1_314 :=
  ec7940_1335_1_523 ec7940_1335_1_46 ec7940_1335_1_317 ec7940_1335_1_314 ec7940_1335_1_529

private theorem ec7940_1335_1_676 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402 ec7940_1335_1_1 ec7940_1335_1_226 :=
  ec7940_1335_1_434 ec7940_1335_1_1 ec7940_1335_1_27 ec7940_1335_1_226 ec7940_1335_1_630

private theorem ec7940_1335_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_542 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_541 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1335_1_542 p) (ec7940_1335_1_541 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base p) (ec7940_1335_1_449 p))

private theorem ec7940_1335_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p) ec7940_1335_1_56 (ec7940_1335_1_439 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_554 p ec7940_1335_1_56 (ec7940_1335_1_106 p) (ec7940_1335_1_439 p) (ec7940_1335_1_555 p)

private theorem ec7940_1335_1_688 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 ec7940_1335_1_415 ec7940_1335_1_15 ec7940_1335_1_213 :=
  ec7940_1335_1_457 ec7940_1335_1_15 ec7940_1335_1_185 ec7940_1335_1_213 ec7940_1335_1_656

private theorem ec7940_1335_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_422 p) ec7940_1335_1_15 ec7940_1335_1_213 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_467 p ec7940_1335_1_15 (ec7940_1335_1_103 p) ec7940_1335_1_213 (ec7940_1335_1_660 p)

private theorem ec7940_1335_1_691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1335_1_88 (ec7940_1335_1_438 p) ec7940_1335_1_15 ec7940_1335_1_213 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_489 p ec7940_1335_1_15 ec7940_1335_1_185 ec7940_1335_1_213 (ec7940_1335_1_665 p)

private theorem ec7940_1335_1_692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p) ec7940_1335_1_42 (ec7940_1335_1_492 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_586 p ec7940_1335_1_42 ec7940_1335_1_116 (ec7940_1335_1_492 p) (ec7940_1335_1_580 p)

private theorem ec7940_1335_1_693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p) ec7940_1335_1_40 (ec7940_1335_1_426 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_592 p ec7940_1335_1_40 (ec7940_1335_1_349 p) (ec7940_1335_1_426 p) (ec7940_1335_1_591 p)

private theorem ec7940_1335_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p) ec7940_1335_1_49 (ec7940_1335_1_538 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_605 p ec7940_1335_1_49 (ec7940_1335_1_77 p) (ec7940_1335_1_538 p) (ec7940_1335_1_604 p)

private theorem ec7940_1335_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471 ec7940_1335_1_10 ec7940_1335_1_214 :=
  ec7940_1335_1_523 ec7940_1335_1_10 ec7940_1335_1_25 ec7940_1335_1_214 ec7940_1335_1_675

private theorem ec7940_1335_1_698 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448 ec7940_1335_1_50 ec7940_1335_1_312 :=
  ec7940_1335_1_505 ec7940_1335_1_50 ec7940_1335_1_27 ec7940_1335_1_312 ec7940_1335_1_673

private theorem ec7940_1335_1_701 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468 ec7940_1335_1_13 ec7940_1335_1_206 :=
  ec7940_1335_1_527 ec7940_1335_1_13 ec7940_1335_1_317 ec7940_1335_1_206 ec7940_1335_1_674

private theorem ec7940_1335_1_704 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p) ec7940_1335_1_37 (ec7940_1335_1_502 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_611 p ec7940_1335_1_37 (ec7940_1335_1_327 p) (ec7940_1335_1_502 p) (ec7940_1335_1_614 p)

private theorem ec7940_1335_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_233 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p)

private theorem ec7940_1335_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p)

private theorem ec7940_1335_1_709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_233 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p)

private theorem ec7940_1335_1_710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) ec7940_1335_1_233 (ec7940_1335_1_705 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p)

private theorem ec7940_1335_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_711 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_711 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_711 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_711 p)

private theorem ec7940_1335_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_711 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_711 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_711 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1335_1_711 p)

private theorem ec7940_1335_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p) ec7940_1335_1_11 ec7940_1335_1_189 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_554 p ec7940_1335_1_11 (ec7940_1335_1_349 p) ec7940_1335_1_189 (ec7940_1335_1_684 p)

private theorem ec7940_1335_1_717 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448 ec7940_1335_1_23 ec7940_1335_1_222 :=
  ec7940_1335_1_505 ec7940_1335_1_23 ec7940_1335_1_25 ec7940_1335_1_222 ec7940_1335_1_698

private theorem ec7940_1335_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p) ec7940_1335_1_49 (ec7940_1335_1_500 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_637 p ec7940_1335_1_49 (ec7940_1335_1_460 p) (ec7940_1335_1_500 p) (ec7940_1335_1_643 p)

private theorem ec7940_1335_1_721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p) ec7940_1335_1_33 (ec7940_1335_1_497 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_638 p ec7940_1335_1_33 (ec7940_1335_1_460 p) (ec7940_1335_1_497 p) (ec7940_1335_1_647 p)

private theorem ec7940_1335_1_722 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p) ec7940_1335_1_3 ec7940_1335_1_200 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_586 p ec7940_1335_1_3 (ec7940_1335_1_408 p) ec7940_1335_1_200 (ec7940_1335_1_692 p)

private theorem ec7940_1335_1_723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p) ec7940_1335_1_22 ec7940_1335_1_195 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_592 p ec7940_1335_1_22 (ec7940_1335_1_333 p) ec7940_1335_1_195 (ec7940_1335_1_693 p)

private theorem ec7940_1335_1_726 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_166 (nat_lit 1)) :=
  ec7940_1335_1_509 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec7940_1335_1_717

private theorem ec7940_1335_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p) ec7940_1335_1_19 (ec7940_1335_1_386 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_605 p ec7940_1335_1_19 (ec7940_1335_1_325 p) (ec7940_1335_1_386 p) (ec7940_1335_1_696 p)

private theorem ec7940_1335_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p) ec7940_1335_1_16 ec7940_1335_1_196 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_611 p ec7940_1335_1_16 (ec7940_1335_1_419 p) ec7940_1335_1_196 (ec7940_1335_1_704 p)

private theorem ec7940_1335_1_732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p)) ec7940_1335_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_80 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_581 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21088264)) (ec7940_1335_1_722 p)

private theorem ec7940_1335_1_734 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p)) ec7940_1335_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_93 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_594 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956039680)) (ec7940_1335_1_723 p)

private theorem ec7940_1335_1_737 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p) ec7940_1335_1_19 (ec7940_1335_1_435 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_637 p ec7940_1335_1_19 ec7940_1335_1_116 (ec7940_1335_1_435 p) (ec7940_1335_1_720 p)

private theorem ec7940_1335_1_738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p) ec7940_1335_1_7 (ec7940_1335_1_427 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_638 p ec7940_1335_1_7 ec7940_1335_1_116 (ec7940_1335_1_427 p) (ec7940_1335_1_721 p)

private theorem ec7940_1335_1_744 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p)) (ec7940_1335_1_408 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_89 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_639 p (nat_lit 1) (ec7940_1335_1_408 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec7940_1335_1_738 p)

private theorem ec7940_1335_1_748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)

private theorem ec7940_1335_1_749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)

private theorem ec7940_1335_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)

private theorem ec7940_1335_1_751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_424 (ec7940_1335_1_746 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)

private theorem ec7940_1335_1_753 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1335_1_752 p)

private theorem ec7940_1335_1_754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1335_1_752 p)

private theorem ec7940_1335_1_755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1335_1_752 p)

private theorem ec7940_1335_1_756 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1335_1_752 p)

private theorem ec7940_1335_1_757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1335_1_752 p)

private theorem ec7940_1335_1_758 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1335_1_752 p)

private theorem ec7940_1335_1_759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1335_1_752 p)

private theorem ec7940_1335_1_760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_752 p)

private theorem ec7940_1335_1_761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1335_1_752 p)

private theorem ec7940_1335_1_762 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) ec7940_1335_1_173 (ec7940_1335_1_689 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_708 p ec7940_1335_1_173 (ec7940_1335_1_550 p) (ec7940_1335_1_689 p) (ec7940_1335_1_710 p)

private theorem ec7940_1335_1_763 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_101 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341 (Nat.add ec7940_1335_1_235 ec7940_1335_1_308) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_101 (nat_lit 0) (ec7940_1335_1_68 ec7940_1335_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1335_1_389) (ec7940_1335_1_396 ec7940_1335_1_2 ec7940_1335_1_101 ec7940_1335_1_205 ec7940_1335_1_387) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1335_1_389 ec7940_1335_1_235 ec7940_1335_1_308 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1335_1_389 ec7940_1335_1_141 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1335_1_389 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_60 (nat_lit 0) ec7940_1335_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1335_1_389) (ec7940_1335_1_388 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1335_1_606) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1335_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_1335_1_60) ec7940_1335_1_101 ec7940_1335_1_144 ec7940_1335_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1335_1_389 ec7940_1335_1_60 ec7940_1335_1_92 (nat_lit 1000000) (ec7940_1335_1_396 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1335_1_606)) (ec7940_1335_1_388 ec7940_1335_1_2 ec7940_1335_1_101 ec7940_1335_1_205 ec7940_1335_1_387) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1335_1_101 ec7940_1335_1_60 Bool.false (nat_lit 1000000) (nat_lit 0) ec7940_1335_1_62)))

private theorem ec7940_1335_1_764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) ec7940_1335_1_317 ec7940_1335_1_462 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1335_1_317) (Nat.mul n ec7940_1335_1_462) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_753 p ec7940_1335_1_317 ec7940_1335_1_462

private theorem ec7940_1335_1_765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_74 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_101 (ec7940_1335_1_74 p) ec7940_1335_1_763 (ec7940_1335_1_245 p)

private theorem ec7940_1335_1_766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1335_1_101) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_74 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec7940_1335_1_101 (ec7940_1335_1_74 p) (ec7940_1335_1_245 p) ec7940_1335_1_763

private theorem ec7940_1335_1_767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (ec7940_1335_1_106 p) ec7940_1335_1_565 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec7940_1335_1_106 p)) (Nat.mul n ec7940_1335_1_565) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_753 p (ec7940_1335_1_106 p) ec7940_1335_1_565

private theorem ec7940_1335_1_768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_74 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_63 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1335_1_74 p) (ec7940_1335_1_63 p) (ec7940_1335_1_192 p) (ec7940_1335_1_765 p)

private theorem ec7940_1335_1_769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_63 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_74 p) (ec7940_1335_1_63 p) (ec7940_1335_1_765 p) (ec7940_1335_1_192 p)

private theorem ec7940_1335_1_771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) ec7940_1335_1_79 (ec7940_1335_1_658 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_708 p ec7940_1335_1_79 (ec7940_1335_1_543 p) (ec7940_1335_1_658 p) (ec7940_1335_1_762 p)

private theorem ec7940_1335_1_773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) ec7940_1335_1_31 (ec7940_1335_1_537 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_708 p ec7940_1335_1_31 (ec7940_1335_1_549 p) (ec7940_1335_1_537 p) (ec7940_1335_1_771 p)

private theorem ec7940_1335_1_774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) ec7940_1335_1_18 (ec7940_1335_1_397 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_708 p ec7940_1335_1_18 (ec7940_1335_1_326 p) (ec7940_1335_1_397 p) (ec7940_1335_1_773 p)

private theorem ec7940_1335_1_775 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_416 (ec7940_1335_1_745 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_416 ec7940_1335_1_26 (ec7940_1335_1_745 p) (ec7940_1335_1_751 p)

private theorem ec7940_1335_1_776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_411 (ec7940_1335_1_743 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_411 (ec7940_1335_1_476 p) (ec7940_1335_1_743 p) (ec7940_1335_1_775 p)

private theorem ec7940_1335_1_777 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_406 (ec7940_1335_1_739 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_406 (ec7940_1335_1_547 p) (ec7940_1335_1_739 p) (ec7940_1335_1_776 p)

private theorem ec7940_1335_1_778 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_399 (ec7940_1335_1_736 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_399 (ec7940_1335_1_345 p) (ec7940_1335_1_736 p) (ec7940_1335_1_777 p)

private theorem ec7940_1335_1_779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_376 (ec7940_1335_1_733 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_376 (ec7940_1335_1_347 p) (ec7940_1335_1_733 p) (ec7940_1335_1_778 p)

private theorem ec7940_1335_1_780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (ec7940_1335_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_367) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_367 (ec7940_1335_1_106 p) (ec7940_1335_1_730 p) (ec7940_1335_1_779 p)

private theorem ec7940_1335_1_781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_367 (ec7940_1335_1_730 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_367 (ec7940_1335_1_106 p) (ec7940_1335_1_730 p) (ec7940_1335_1_779 p)

private theorem ec7940_1335_1_782 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_510 (Nat.add ec7940_1335_1_403 ec7940_1335_1_610) (Bool.or Bool.true Bool.true) :=
  ec7940_1335_1_516 ec7940_1335_1_403 ec7940_1335_1_610 Bool.true Bool.true (ec7940_1335_1_517 ec7940_1335_1_377 Bool.true (nat_lit 38399) (ec7940_1335_1_513 ec7940_1335_1_99 ec7940_1335_1_69 ec7940_1335_1_267 ec7940_1335_1_288 (ec7940_1335_1_578 (nat_lit 69) ec7940_1335_1_726) (ec7940_1335_1_514 ec7940_1335_1_25 ec7940_1335_1_271 (nat_lit 100) (ec7940_1335_1_503 ec7940_1335_1_23 ec7940_1335_1_25 ec7940_1335_1_222 ec7940_1335_1_698)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471 (Nat.add ec7940_1335_1_364 ec7940_1335_1_374) ec7940_1335_1_99 ec7940_1335_1_69 (Nat.mul (nat_lit 69) ec7940_1335_1_147) (Nat.mul (nat_lit 100) ec7940_1335_1_215) (ec7940_1335_1_534 ec7940_1335_1_60 ec7940_1335_1_147 (nat_lit 69) (ec7940_1335_1_528 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec7940_1335_1_697)) (ec7940_1335_1_532 ec7940_1335_1_25 ec7940_1335_1_215 (nat_lit 100) (ec7940_1335_1_526 ec7940_1335_1_10 ec7940_1335_1_25 ec7940_1335_1_214 ec7940_1335_1_675)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1335_1_519 ec7940_1335_1_364 ec7940_1335_1_374 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1335_1_519 ec7940_1335_1_99 ec7940_1335_1_324 ec7940_1335_1_224 ec7940_1335_1_292 (ec7940_1335_1_532 ec7940_1335_1_60 ec7940_1335_1_151 (nat_lit 69) (ec7940_1335_1_526 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec7940_1335_1_697)) (ec7940_1335_1_534 ec7940_1335_1_317 ec7940_1335_1_268 (nat_lit 100) (ec7940_1335_1_528 ec7940_1335_1_46 ec7940_1335_1_317 ec7940_1335_1_314 ec7940_1335_1_529)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1335_1_519 ec7940_1335_1_350 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1335_1_519 ec7940_1335_1_317 ec7940_1335_1_25 ec7940_1335_1_254 ec7940_1335_1_198 (ec7940_1335_1_526 ec7940_1335_1_46 ec7940_1335_1_317 ec7940_1335_1_314 ec7940_1335_1_529) (ec7940_1335_1_528 ec7940_1335_1_10 ec7940_1335_1_25 ec7940_1335_1_214 ec7940_1335_1_675) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec7940_1335_1_516 ec7940_1335_1_407 ec7940_1335_1_495 Bool.true Bool.false (ec7940_1335_1_517 ec7940_1335_1_384 Bool.true (nat_lit 99) (ec7940_1335_1_513 ec7940_1335_1_110 ec7940_1335_1_65 ec7940_1335_1_269 ec7940_1335_1_300 (ec7940_1335_1_578 (nat_lit 61479) ec7940_1335_1_726) (ec7940_1335_1_514 ec7940_1335_1_27 ec7940_1335_1_287 (nat_lit 6400) (ec7940_1335_1_503 ec7940_1335_1_50 ec7940_1335_1_27 ec7940_1335_1_312 ec7940_1335_1_673)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402 (Nat.add ec7940_1335_1_383 ec7940_1335_1_379) ec7940_1335_1_110 ec7940_1335_1_65 (Nat.mul (nat_lit 61479) ec7940_1335_1_170) (Nat.mul (nat_lit 6400) ec7940_1335_1_227) (ec7940_1335_1_441 ec7940_1335_1_60 ec7940_1335_1_170 (nat_lit 61479) (ec7940_1335_1_433 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec7940_1335_1_676)) (ec7940_1335_1_444 ec7940_1335_1_27 ec7940_1335_1_227 (nat_lit 6400) (ec7940_1335_1_430 ec7940_1335_1_1 ec7940_1335_1_27 ec7940_1335_1_226 ec7940_1335_1_630)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1335_1_431 ec7940_1335_1_383 ec7940_1335_1_379 Bool.true Bool.false (ec7940_1335_1_443 ec7940_1335_1_368 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1335_1_431 ec7940_1335_1_104 ec7940_1335_1_67 ec7940_1335_1_212 ec7940_1335_1_283 (ec7940_1335_1_444 ec7940_1335_1_60 ec7940_1335_1_167 (nat_lit 20493) (ec7940_1335_1_430 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec7940_1335_1_676)) (ec7940_1335_1_441 ec7940_1335_1_29 ec7940_1335_1_265 (nat_lit 12800) (ec7940_1335_1_433 ec7940_1335_1_34 ec7940_1335_1_29 ec7940_1335_1_311 ec7940_1335_1_436)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468 (Nat.add ec7940_1335_1_373 ec7940_1335_1_405) ec7940_1335_1_104 ec7940_1335_1_67 (Nat.mul (nat_lit 20493) ec7940_1335_1_158) (Nat.mul (nat_lit 12800) ec7940_1335_1_249) (ec7940_1335_1_535 ec7940_1335_1_60 ec7940_1335_1_158 (nat_lit 20493) (ec7940_1335_1_525 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec7940_1335_1_701)) (ec7940_1335_1_533 ec7940_1335_1_29 ec7940_1335_1_249 (nat_lit 12800) (ec7940_1335_1_530 ec7940_1335_1_45 ec7940_1335_1_29 ec7940_1335_1_418 ec7940_1335_1_522)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1335_1_521 ec7940_1335_1_373 ec7940_1335_1_405 Bool.true Bool.false (ec7940_1335_1_531 ec7940_1335_1_354 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1335_1_521 ec7940_1335_1_99 ec7940_1335_1_324 ec7940_1335_1_202 ec7940_1335_1_257 (ec7940_1335_1_533 ec7940_1335_1_60 ec7940_1335_1_138 (nat_lit 69) (ec7940_1335_1_530 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec7940_1335_1_701)) (ec7940_1335_1_535 ec7940_1335_1_317 ec7940_1335_1_194 (nat_lit 100) (ec7940_1335_1_525 ec7940_1335_1_13 ec7940_1335_1_317 ec7940_1335_1_206 ec7940_1335_1_674)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec7940_1335_1_531 ec7940_1335_1_375 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec7940_1335_1_521 ec7940_1335_1_323 ec7940_1335_1_66 ec7940_1335_1_253 ec7940_1335_1_281 (ec7940_1335_1_533 ec7940_1335_1_317 ec7940_1335_1_228 (nat_lit 594) (ec7940_1335_1_530 ec7940_1335_1_13 ec7940_1335_1_317 ec7940_1335_1_206 ec7940_1335_1_674)) (ec7940_1335_1_535 ec7940_1335_1_29 ec7940_1335_1_261 (nat_lit 256) (ec7940_1335_1_525 ec7940_1335_1_45 ec7940_1335_1_29 ec7940_1335_1_418 ec7940_1335_1_522)) ec7940_1335_1_246)))))) (ec7940_1335_1_443 ec7940_1335_1_363 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1335_1_431 ec7940_1335_1_57 ec7940_1335_1_27 ec7940_1335_1_293 ec7940_1335_1_230 (ec7940_1335_1_444 ec7940_1335_1_29 ec7940_1335_1_262 (nat_lit 6) (ec7940_1335_1_430 ec7940_1335_1_34 ec7940_1335_1_29 ec7940_1335_1_311 ec7940_1335_1_436)) (ec7940_1335_1_433 ec7940_1335_1_1 ec7940_1335_1_27 ec7940_1335_1_226 ec7940_1335_1_630) ec7940_1335_1_113)))))) (ec7940_1335_1_517 ec7940_1335_1_482 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1335_1_510 ec7940_1335_1_225 ec7940_1335_1_26 ec7940_1335_1_395 ec7940_1335_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec7940_1335_1_510 ec7940_1335_1_59 ec7940_1335_1_27 ec7940_1335_1_285 ec7940_1335_1_286 (ec7940_1335_1_515 ec7940_1335_1_25 ec7940_1335_1_270 (nat_lit 6) (ec7940_1335_1_509 ec7940_1335_1_23 ec7940_1335_1_25 ec7940_1335_1_222 ec7940_1335_1_698)) (ec7940_1335_1_509 ec7940_1335_1_50 ec7940_1335_1_27 ec7940_1335_1_312 ec7940_1335_1_673)) (ec7940_1335_1_503 ec7940_1335_1_94 ec7940_1335_1_26 ec7940_1335_1_393 ec7940_1335_1_508) ec7940_1335_1_244)))

private theorem ec7940_1335_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1335_1_106 p)) (Nat.mul (nat_lit 8) ec7940_1335_1_565) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_767 p (nat_lit 8) (ec7940_1335_1_780 p)

private theorem ec7940_1335_1_784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec7940_1335_1_106 p))) (Nat.mul (nat_lit 16) ec7940_1335_1_564) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_754 p (ec7940_1335_1_106 p) ec7940_1335_1_564 (nat_lit 16) (ec7940_1335_1_750 p ec7940_1335_1_367 (ec7940_1335_1_106 p) (ec7940_1335_1_730 p) (ec7940_1335_1_779 p))

private theorem ec7940_1335_1_785 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1335_1_106 p)) (Nat.mul (nat_lit 2) ec7940_1335_1_565) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_767 p (nat_lit 2) (ec7940_1335_1_780 p)

private theorem ec7940_1335_1_786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1335_1_103 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_353) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_353 (ec7940_1335_1_103 p) (ec7940_1335_1_725 p) (ec7940_1335_1_781 p)

private theorem ec7940_1335_1_787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_353 (ec7940_1335_1_725 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_353 (ec7940_1335_1_103 p) (ec7940_1335_1_725 p) (ec7940_1335_1_781 p)

private theorem ec7940_1335_1_788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (ec7940_1335_1_103 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_353) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_353 (ec7940_1335_1_103 p) (ec7940_1335_1_725 p) (ec7940_1335_1_781 p)

private theorem ec7940_1335_1_789 :
    @LT.lt Real Real.instLT ec7940_1335_1_123 ec7940_1335_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448 (Nat.add ec7940_1335_1_403 ec7940_1335_1_610) ec7940_1335_1_123 ec7940_1335_1_71 (Nat.mul (nat_lit 3519) ec7940_1335_1_234) (Nat.mul (nat_lit 256) ec7940_1335_1_298) (ec7940_1335_1_514 ec7940_1335_1_60 ec7940_1335_1_234 (nat_lit 3519) (ec7940_1335_1_503 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec7940_1335_1_717)) (ec7940_1335_1_515 ec7940_1335_1_26 ec7940_1335_1_298 (nat_lit 256) (ec7940_1335_1_509 ec7940_1335_1_94 ec7940_1335_1_26 ec7940_1335_1_393 ec7940_1335_1_508)) (nat_lit 2499) ((by decide +kernel)) ec7940_1335_1_782

private theorem ec7940_1335_1_790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (ec7940_1335_1_345 p) ec7940_1335_1_572 → @Eq Real (ec7940_1335_1_345 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec7940_1335_1_106 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_570 ec7940_1335_1_572) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_758 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec7940_1335_1_106 p)) (ec7940_1335_1_345 p) ec7940_1335_1_570 ec7940_1335_1_572 (ec7940_1335_1_784 p)

private theorem ec7940_1335_1_791 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (ec7940_1335_1_106 p) ec7940_1335_1_565 → @LE.le Real Real.instLE (ec7940_1335_1_103 p) (ec7940_1335_1_106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_556 ec7940_1335_1_565) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_757 p (ec7940_1335_1_103 p) (ec7940_1335_1_106 p) ec7940_1335_1_556 ec7940_1335_1_565 (ec7940_1335_1_786 p)

private theorem ec7940_1335_1_792 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_455 (Nat.add ec7940_1335_1_203 ec7940_1335_1_290) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1335_1_455 ec7940_1335_1_123 ec7940_1335_1_71 ec7940_1335_1_203 ec7940_1335_1_290 (ec7940_1335_1_465 ec7940_1335_1_60 ec7940_1335_1_143 (nat_lit 3519) (ec7940_1335_1_458 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec7940_1335_1_688)) (ec7940_1335_1_463 ec7940_1335_1_26 ec7940_1335_1_247 (nat_lit 256) (ec7940_1335_1_456 ec7940_1335_1_48 ec7940_1335_1_26 ec7940_1335_1_357 ec7940_1335_1_459)) ec7940_1335_1_789

private theorem ec7940_1335_1_793 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_332 (ec7940_1335_1_718 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_332 ec7940_1335_1_185 (ec7940_1335_1_718 p) (ec7940_1335_1_787 p)

private theorem ec7940_1335_1_794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) ec7940_1335_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_332) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_332 ec7940_1335_1_185 (ec7940_1335_1_718 p) (ec7940_1335_1_787 p)

private theorem ec7940_1335_1_795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_185) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_332) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_332 ec7940_1335_1_185 (ec7940_1335_1_718 p) (ec7940_1335_1_787 p)

private theorem ec7940_1335_1_796 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_455 ec7940_1335_1_372 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_455 (Nat.add ec7940_1335_1_360 ec7940_1335_1_372) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1335_1_455 ec7940_1335_1_360 ec7940_1335_1_372 Bool.true Bool.false ec7940_1335_1_792

private theorem ec7940_1335_1_797 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1335_1_455 (Nat.add ec7940_1335_1_360 ec7940_1335_1_372) (Bool.or Bool.true Bool.false) :=
  ec7940_1335_1_796 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1335_1_455 ec7940_1335_1_348 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1335_1_455 ec7940_1335_1_26 ec7940_1335_1_185 ec7940_1335_1_256 ec7940_1335_1_210 (ec7940_1335_1_458 ec7940_1335_1_48 ec7940_1335_1_26 ec7940_1335_1_357 ec7940_1335_1_459) (ec7940_1335_1_456 ec7940_1335_1_15 ec7940_1335_1_185 ec7940_1335_1_213 ec7940_1335_1_656) ec7940_1335_1_310))

private theorem ec7940_1335_1_798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (ec7940_1335_1_103 p) ec7940_1335_1_557 → @LE.le Real Real.instLE ec7940_1335_1_185 (ec7940_1335_1_103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_548 ec7940_1335_1_557) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_757 p ec7940_1335_1_185 (ec7940_1335_1_103 p) ec7940_1335_1_548 ec7940_1335_1_557 (ec7940_1335_1_795 p)

private theorem ec7940_1335_1_799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) ec7940_1335_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_316) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_316 ec7940_1335_1_28 (ec7940_1335_1_716 p) (ec7940_1335_1_793 p)

private theorem ec7940_1335_1_800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_316) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_316 ec7940_1335_1_28 (ec7940_1335_1_716 p) (ec7940_1335_1_793 p)

private theorem ec7940_1335_1_801 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_316 (ec7940_1335_1_716 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_316 ec7940_1335_1_28 (ec7940_1335_1_716 p) (ec7940_1335_1_793 p)

private theorem ec7940_1335_1_802 :
    @LT.lt Real Real.instLT ec7940_1335_1_123 ec7940_1335_1_236 :=
  ec7940_1335_1_160 ec7940_1335_1_415 (Nat.add ec7940_1335_1_360 ec7940_1335_1_372) ec7940_1335_1_123 ec7940_1335_1_236 ec7940_1335_1_218 (Nat.mul (nat_lit 256) ec7940_1335_1_229) (ec7940_1335_1_463 ec7940_1335_1_60 ec7940_1335_1_169 (nat_lit 3519) (ec7940_1335_1_456 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec7940_1335_1_688)) (ec7940_1335_1_465 ec7940_1335_1_185 ec7940_1335_1_229 (nat_lit 256) (ec7940_1335_1_458 ec7940_1335_1_15 ec7940_1335_1_185 ec7940_1335_1_213 ec7940_1335_1_656)) (nat_lit 0) ((by decide +kernel)) ec7940_1335_1_797

private theorem ec7940_1335_1_803 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1335_1_345 p) (ec7940_1335_1_547 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_574 ec7940_1335_1_575) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_757 p (ec7940_1335_1_345 p) (ec7940_1335_1_547 p) ec7940_1335_1_574 ec7940_1335_1_575 (ec7940_1335_1_750 p ec7940_1335_1_399 (ec7940_1335_1_345 p) (ec7940_1335_1_736 p) (ec7940_1335_1_777 p)) (ec7940_1335_1_749 p ec7940_1335_1_406 (ec7940_1335_1_547 p) (ec7940_1335_1_739 p) (ec7940_1335_1_776 p))

private theorem ec7940_1335_1_804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1335_1_28)) (Nat.mul (nat_lit 256) ec7940_1335_1_545) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_754 p ec7940_1335_1_28 ec7940_1335_1_545 (nat_lit 256) (ec7940_1335_1_800 p)

private theorem ec7940_1335_1_805 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_485 p) (Nat.add ec7940_1335_1_203 ec7940_1335_1_255) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1335_1_485 p) ec7940_1335_1_123 ec7940_1335_1_236 ec7940_1335_1_203 ec7940_1335_1_255 (ec7940_1335_1_493 p ec7940_1335_1_60 ec7940_1335_1_143 (nat_lit 3519) (ec7940_1335_1_487 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1335_1_691 p))) (ec7940_1335_1_494 p ec7940_1335_1_185 ec7940_1335_1_210 (nat_lit 256) (ec7940_1335_1_488 p ec7940_1335_1_15 ec7940_1335_1_185 ec7940_1335_1_213 (ec7940_1335_1_665 p))) ec7940_1335_1_802

private theorem ec7940_1335_1_806 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_485 p) ec7940_1335_1_370 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_485 p) (Nat.add ec7940_1335_1_343 ec7940_1335_1_370) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_485 p) ec7940_1335_1_343 ec7940_1335_1_370 Bool.true Bool.false (ec7940_1335_1_805 p)

private theorem ec7940_1335_1_807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_309 (ec7940_1335_1_700 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_309 (ec7940_1335_1_351 p) (ec7940_1335_1_700 p) (ec7940_1335_1_801 p)

private theorem ec7940_1335_1_808 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (ec7940_1335_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_309) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_309 (ec7940_1335_1_351 p) (ec7940_1335_1_700 p) (ec7940_1335_1_801 p)

private theorem ec7940_1335_1_809 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1335_1_351 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_309) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_309 (ec7940_1335_1_351 p) (ec7940_1335_1_700 p) (ec7940_1335_1_801 p)

private theorem ec7940_1335_1_810 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec7940_1335_1_317) ec7940_1335_1_480 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1335_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec7940_1335_1_317) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_546 ec7940_1335_1_480) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_757 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1335_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec7940_1335_1_317) ec7940_1335_1_546 ec7940_1335_1_480 (ec7940_1335_1_804 p)

private theorem ec7940_1335_1_811 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) ec7940_1335_1_28 ec7940_1335_1_544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_351 p) ec7940_1335_1_28) (Nat.add ec7940_1335_1_540 ec7940_1335_1_544) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_755 p (ec7940_1335_1_351 p) ec7940_1335_1_28 ec7940_1335_1_540 ec7940_1335_1_544 (ec7940_1335_1_808 p)

private theorem ec7940_1335_1_812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (ec7940_1335_1_349 p) ec7940_1335_1_491 → @Eq Real (ec7940_1335_1_351 p) (ec7940_1335_1_349 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_539 ec7940_1335_1_491) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_761 p (ec7940_1335_1_351 p) (ec7940_1335_1_349 p) ec7940_1335_1_539 ec7940_1335_1_491 (ec7940_1335_1_809 p)

private theorem ec7940_1335_1_813 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (ec7940_1335_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_299) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_299 (ec7940_1335_1_432 p) (ec7940_1335_1_686 p) (ec7940_1335_1_807 p)

private theorem ec7940_1335_1_814 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_299 (ec7940_1335_1_686 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_299 (ec7940_1335_1_432 p) (ec7940_1335_1_686 p) (ec7940_1335_1_807 p)

private theorem ec7940_1335_1_815 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1335_1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_299) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_299 (ec7940_1335_1_432 p) (ec7940_1335_1_686 p) (ec7940_1335_1_807 p)

private theorem ec7940_1335_1_816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1335_1_185 ec7940_1335_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_589 ec7940_1335_1_551) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_758 p ec7940_1335_1_26 ec7940_1335_1_185 ec7940_1335_1_589 ec7940_1335_1_551 (ec7940_1335_1_750 p ec7940_1335_1_416 ec7940_1335_1_26 (ec7940_1335_1_745 p) (ec7940_1335_1_751 p)) (ec7940_1335_1_794 p)

private theorem ec7940_1335_1_817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_589 ec7940_1335_1_551) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_816 p ec7940_1335_1_310

private theorem ec7940_1335_1_818 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_485 p) (Nat.add ec7940_1335_1_343 ec7940_1335_1_370) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_806 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1335_1_485 p) ec7940_1335_1_355 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1335_1_485 p) ec7940_1335_1_185 (ec7940_1335_1_103 p) ec7940_1335_1_229 ec7940_1335_1_247 (ec7940_1335_1_487 p ec7940_1335_1_15 ec7940_1335_1_185 ec7940_1335_1_213 (ec7940_1335_1_665 p)) (ec7940_1335_1_488 p ec7940_1335_1_48 (ec7940_1335_1_103 p) ec7940_1335_1_357 (ec7940_1335_1_486 p)) (ec7940_1335_1_766 p)))

private theorem ec7940_1335_1_819 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1335_1_123 (ec7940_1335_1_184 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_160 (ec7940_1335_1_438 p) ec7940_1335_1_501 ec7940_1335_1_123 (ec7940_1335_1_184 p) ec7940_1335_1_218 ec7940_1335_1_291 (ec7940_1335_1_494 p ec7940_1335_1_60 ec7940_1335_1_169 (nat_lit 3519) (ec7940_1335_1_488 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1335_1_691 p))) (ec7940_1335_1_493 p (ec7940_1335_1_103 p) ec7940_1335_1_256 (nat_lit 256) (ec7940_1335_1_487 p ec7940_1335_1_48 (ec7940_1335_1_103 p) ec7940_1335_1_357 (ec7940_1335_1_486 p))) (nat_lit 0) ((by decide +kernel)) (ec7940_1335_1_818 p)

private theorem ec7940_1335_1_820 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_294 (ec7940_1335_1_663 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_294 (ec7940_1335_1_417 p) (ec7940_1335_1_663 p) (ec7940_1335_1_814 p)

private theorem ec7940_1335_1_821 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1335_1_417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_294) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_294 (ec7940_1335_1_417 p) (ec7940_1335_1_663 p) (ec7940_1335_1_814 p)

private theorem ec7940_1335_1_822 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (ec7940_1335_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_294) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_294 (ec7940_1335_1_417 p) (ec7940_1335_1_663 p) (ec7940_1335_1_814 p)

private theorem ec7940_1335_1_823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 6143)) ec7940_1335_1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_667 Bool.false (nat_lit 6143) (ec7940_1335_1_817 p)

private theorem ec7940_1335_1_824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_351 p) ec7940_1335_1_28) ec7940_1335_1_654 → @Eq Real (ec7940_1335_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_351 p) ec7940_1335_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_520 ec7940_1335_1_654) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_761 p (ec7940_1335_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_351 p) ec7940_1335_1_28) ec7940_1335_1_520 ec7940_1335_1_654 (ec7940_1335_1_815 p)

private theorem ec7940_1335_1_825 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_470 p) (Nat.add ec7940_1335_1_203 ec7940_1335_1_255) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1335_1_470 p) ec7940_1335_1_123 (ec7940_1335_1_184 p) ec7940_1335_1_203 ec7940_1335_1_255 (ec7940_1335_1_481 p ec7940_1335_1_60 ec7940_1335_1_143 (nat_lit 3519) (ec7940_1335_1_466 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1335_1_690 p))) (ec7940_1335_1_484 p (ec7940_1335_1_103 p) ec7940_1335_1_210 (nat_lit 256) (ec7940_1335_1_472 p ec7940_1335_1_15 (ec7940_1335_1_103 p) ec7940_1335_1_213 (ec7940_1335_1_660 p))) (ec7940_1335_1_819 p)

private theorem ec7940_1335_1_826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_470 p) ec7940_1335_1_370 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_470 p) (Nat.add ec7940_1335_1_343 ec7940_1335_1_370) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_470 p) ec7940_1335_1_343 ec7940_1335_1_370 Bool.true Bool.false (ec7940_1335_1_825 p)

private theorem ec7940_1335_1_827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) ec7940_1335_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_251) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_251 ec7940_1335_1_29 (ec7940_1335_1_652 p) (ec7940_1335_1_820 p)

private theorem ec7940_1335_1_828 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_251) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_251 ec7940_1335_1_29 (ec7940_1335_1_652 p) (ec7940_1335_1_820 p)

private theorem ec7940_1335_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_251 (ec7940_1335_1_652 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_251 ec7940_1335_1_29 (ec7940_1335_1_652 p) (ec7940_1335_1_820 p)

private theorem ec7940_1335_1_830 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) ec7940_1335_1_329 ec7940_1335_1_474 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_417 p) ec7940_1335_1_329) (Nat.add ec7940_1335_1_504 ec7940_1335_1_474) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_755 p (ec7940_1335_1_417 p) ec7940_1335_1_329 ec7940_1335_1_504 ec7940_1335_1_474 (ec7940_1335_1_822 p)

private theorem ec7940_1335_1_831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (ec7940_1335_1_432 p) ec7940_1335_1_524 → @Eq Real (ec7940_1335_1_417 p) (ec7940_1335_1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_507 ec7940_1335_1_524) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_761 p (ec7940_1335_1_417 p) (ec7940_1335_1_432 p) ec7940_1335_1_507 ec7940_1335_1_524 (ec7940_1335_1_821 p)

private theorem ec7940_1335_1_832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1335_1_29) (Nat.mul (nat_lit 256) ec7940_1335_1_499) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_753 p ec7940_1335_1_29 ec7940_1335_1_499 (nat_lit 256) (ec7940_1335_1_827 p)

private theorem ec7940_1335_1_833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1335_1_29)) (Nat.mul (nat_lit 6) ec7940_1335_1_498) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_754 p ec7940_1335_1_29 ec7940_1335_1_498 (nat_lit 6) (ec7940_1335_1_828 p)

private theorem ec7940_1335_1_834 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1335_1_349 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_231) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_231 (ec7940_1335_1_349 p) (ec7940_1335_1_598 p) (ec7940_1335_1_829 p)

private theorem ec7940_1335_1_835 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_231 (ec7940_1335_1_598 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_231 (ec7940_1335_1_349 p) (ec7940_1335_1_598 p) (ec7940_1335_1_829 p)

private theorem ec7940_1335_1_836 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (ec7940_1335_1_349 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_231) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_231 (ec7940_1335_1_349 p) (ec7940_1335_1_598 p) (ec7940_1335_1_829 p)

private theorem ec7940_1335_1_837 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1335_1_345 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec7940_1335_1_106 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_570 ec7940_1335_1_572) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_790 p (ec7940_1335_1_749 p ec7940_1335_1_399 (ec7940_1335_1_345 p) (ec7940_1335_1_736 p) (ec7940_1335_1_777 p))

private theorem ec7940_1335_1_838 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_570 ec7940_1335_1_572) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_837 p (ec7940_1335_1_296 p).2.1

private theorem ec7940_1335_1_839 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_470 p) (Nat.add ec7940_1335_1_343 ec7940_1335_1_370) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_826 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1335_1_470 p) ec7940_1335_1_355 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1335_1_470 p) (ec7940_1335_1_103 p) (ec7940_1335_1_106 p) ec7940_1335_1_229 ec7940_1335_1_247 (ec7940_1335_1_466 p ec7940_1335_1_15 (ec7940_1335_1_103 p) ec7940_1335_1_213 (ec7940_1335_1_660 p)) (ec7940_1335_1_472 p ec7940_1335_1_48 (ec7940_1335_1_106 p) (ec7940_1335_1_334 p) (ec7940_1335_1_473 p)) (ec7940_1335_1_768 p)))

private theorem ec7940_1335_1_840 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) ec7940_1335_1_27 ec7940_1335_1_479 → @Eq Real ec7940_1335_1_27 ec7940_1335_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_506 ec7940_1335_1_479) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_758 p ec7940_1335_1_57 ec7940_1335_1_27 ec7940_1335_1_506 ec7940_1335_1_479 (ec7940_1335_1_833 p)

private theorem ec7940_1335_1_841 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_168 (ec7940_1335_1_561 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_168 ec7940_1335_1_27 (ec7940_1335_1_561 p) (ec7940_1335_1_835 p)

private theorem ec7940_1335_1_842 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_168) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_168 ec7940_1335_1_27 (ec7940_1335_1_561 p) (ec7940_1335_1_835 p)

private theorem ec7940_1335_1_843 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) ec7940_1335_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_168) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_168 ec7940_1335_1_27 (ec7940_1335_1_561 p) (ec7940_1335_1_835 p)

private theorem ec7940_1335_1_844 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1335_1_123 (ec7940_1335_1_186 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_160 (ec7940_1335_1_422 p) ec7940_1335_1_501 ec7940_1335_1_123 (ec7940_1335_1_186 p) ec7940_1335_1_218 ec7940_1335_1_291 (ec7940_1335_1_484 p ec7940_1335_1_60 ec7940_1335_1_169 (nat_lit 3519) (ec7940_1335_1_472 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1335_1_690 p))) (ec7940_1335_1_481 p (ec7940_1335_1_106 p) ec7940_1335_1_256 (nat_lit 256) (ec7940_1335_1_466 p ec7940_1335_1_48 (ec7940_1335_1_106 p) (ec7940_1335_1_334 p) (ec7940_1335_1_473 p))) (nat_lit 0) ((by decide +kernel)) (ec7940_1335_1_839 p)

private theorem ec7940_1335_1_845 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (ec7940_1335_1_180 p) ec7940_1335_1_569 → @Eq Real (ec7940_1335_1_349 p) (ec7940_1335_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_490 ec7940_1335_1_569) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_761 p (ec7940_1335_1_349 p) (ec7940_1335_1_180 p) ec7940_1335_1_490 ec7940_1335_1_569 (ec7940_1335_1_834 p)

private theorem ec7940_1335_1_846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 1023)) ec7940_1335_1_666) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_666 Bool.false (nat_lit 1023) (ec7940_1335_1_838 p)

private theorem ec7940_1335_1_847 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1335_1_347 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1335_1_106 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_566 ec7940_1335_1_568) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_761 p (ec7940_1335_1_347 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1335_1_106 p)) ec7940_1335_1_566 ec7940_1335_1_568 (ec7940_1335_1_750 p ec7940_1335_1_376 (ec7940_1335_1_347 p) (ec7940_1335_1_733 p) (ec7940_1335_1_778 p)) (ec7940_1335_1_783 p)

private theorem ec7940_1335_1_848 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_566 ec7940_1335_1_568) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_847 p (ec7940_1335_1_108 p ec7940_1335_1_51 ((by decide +kernel))).2.2.1

private theorem ec7940_1335_1_849 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_317) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_81 ec7940_1335_1_317 (ec7940_1335_1_413 p) (ec7940_1335_1_841 p)

private theorem ec7940_1335_1_850 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) ec7940_1335_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_81 ec7940_1335_1_317 (ec7940_1335_1_413 p) (ec7940_1335_1_841 p)

private theorem ec7940_1335_1_851 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_81 (ec7940_1335_1_413 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_81 ec7940_1335_1_317 (ec7940_1335_1_413 p) (ec7940_1335_1_841 p)

private theorem ec7940_1335_1_852 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_552 p) (Nat.add ec7940_1335_1_220 ec7940_1335_1_284) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1335_1_552 p) ec7940_1335_1_123 (ec7940_1335_1_186 p) ec7940_1335_1_220 ec7940_1335_1_284 (ec7940_1335_1_560 p ec7940_1335_1_60 ec7940_1335_1_179 (nat_lit 3519) (ec7940_1335_1_553 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31224)) (ec7940_1335_1_715 p))) (ec7940_1335_1_559 p (ec7940_1335_1_106 p) ec7940_1335_1_264 (nat_lit 256) (ec7940_1335_1_558 p ec7940_1335_1_56 (ec7940_1335_1_106 p) (ec7940_1335_1_439 p) (ec7940_1335_1_555 p))) (ec7940_1335_1_844 p)

private theorem ec7940_1335_1_853 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_552 p) (Nat.mul (Nat.succ (nat_lit 1)) ec7940_1335_1_369) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_562 p ec7940_1335_1_369 Bool.true (nat_lit 1) (ec7940_1335_1_852 p)

private theorem ec7940_1335_1_854 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_552 p) ec7940_1335_1_382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_552 p) (Nat.add ec7940_1335_1_381 ec7940_1335_1_382) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_552 p) ec7940_1335_1_381 ec7940_1335_1_382 Bool.true Bool.false (ec7940_1335_1_853 p)

private theorem ec7940_1335_1_855 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 1023)) ec7940_1335_1_664) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_664 Bool.false (nat_lit 1023) (ec7940_1335_1_848 p)

private theorem ec7940_1335_1_856 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_38 ec7940_1335_1_25 (ec7940_1335_1_352 p) (ec7940_1335_1_851 p)

private theorem ec7940_1335_1_857 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_38 (ec7940_1335_1_352 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_38 ec7940_1335_1_25 (ec7940_1335_1_352 p) (ec7940_1335_1_851 p)

private theorem ec7940_1335_1_858 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) ec7940_1335_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_38 ec7940_1335_1_25 (ec7940_1335_1_352 p) (ec7940_1335_1_851 p)

private theorem ec7940_1335_1_859 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec7940_1335_1_317) (Nat.mul (nat_lit 719) ec7940_1335_1_462) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_764 p (nat_lit 719) (ec7940_1335_1_850 p)

private theorem ec7940_1335_1_860 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1335_1_317)) (Nat.mul (nat_lit 594) ec7940_1335_1_464) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_754 p ec7940_1335_1_317 ec7940_1335_1_464 (nat_lit 594) (ec7940_1335_1_849 p)

private theorem ec7940_1335_1_861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1335_1_317) (Nat.mul (nat_lit 100) ec7940_1335_1_462) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_764 p (nat_lit 100) (ec7940_1335_1_850 p)

private theorem ec7940_1335_1_862 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_1335_1_317) (Nat.mul (nat_lit 1) ec7940_1335_1_462) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_764 p (nat_lit 1) (ec7940_1335_1_850 p)

private theorem ec7940_1335_1_863 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) ec7940_1335_1_25 ec7940_1335_1_451 → @Eq Real ec7940_1335_1_25 ec7940_1335_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_464 ec7940_1335_1_451) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_758 p ec7940_1335_1_317 ec7940_1335_1_25 ec7940_1335_1_464 ec7940_1335_1_451 (ec7940_1335_1_849 p)

private theorem ec7940_1335_1_864 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_552 p) (Nat.add ec7940_1335_1_381 ec7940_1335_1_382) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_854 p (ec7940_1335_1_562 p ec7940_1335_1_361 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1335_1_552 p) (ec7940_1335_1_180 p) (ec7940_1335_1_349 p) ec7940_1335_1_282 ec7940_1335_1_219 (ec7940_1335_1_560 p (ec7940_1335_1_106 p) ec7940_1335_1_248 (nat_lit 2) (ec7940_1335_1_553 p ec7940_1335_1_56 (ec7940_1335_1_106 p) (ec7940_1335_1_439 p) (ec7940_1335_1_555 p))) (ec7940_1335_1_558 p ec7940_1335_1_11 (ec7940_1335_1_349 p) ec7940_1335_1_189 (ec7940_1335_1_684 p)) (ec7940_1335_1_303 p)))

private theorem ec7940_1335_1_865 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1335_1_103 p) (ec7940_1335_1_106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_556 ec7940_1335_1_565) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_791 p (ec7940_1335_1_780 p)

private theorem ec7940_1335_1_866 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_670 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_668 ec7940_1335_1_670) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_668 ec7940_1335_1_670 Bool.false Bool.false (ec7940_1335_1_855 p)

private theorem ec7940_1335_1_867 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) ec7940_1335_1_8 (ec7940_1335_1_276 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_748 p ec7940_1335_1_8 ec7940_1335_1_60 (ec7940_1335_1_276 p) (ec7940_1335_1_857 p)

private theorem ec7940_1335_1_868 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) ec7940_1335_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 ec7940_1335_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p ec7940_1335_1_8 ec7940_1335_1_60 (ec7940_1335_1_276 p) (ec7940_1335_1_857 p)

private theorem ec7940_1335_1_869 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 ec7940_1335_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p ec7940_1335_1_8 ec7940_1335_1_60 (ec7940_1335_1_276 p) (ec7940_1335_1_857 p)

private theorem ec7940_1335_1_870 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1335_1_25)) (Nat.mul (nat_lit 6) ec7940_1335_1_452) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_754 p ec7940_1335_1_25 ec7940_1335_1_452 (nat_lit 6) (ec7940_1335_1_856 p)

private theorem ec7940_1335_1_871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) ec7940_1335_1_66 ec7940_1335_1_511 → @LE.le Real Real.instLE ec7940_1335_1_323 ec7940_1335_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_483 ec7940_1335_1_511) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_757 p ec7940_1335_1_323 ec7940_1335_1_66 ec7940_1335_1_483 ec7940_1335_1_511 (ec7940_1335_1_860 p)

private theorem ec7940_1335_1_872 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_556 ec7940_1335_1_565) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_865 p (ec7940_1335_1_768 p)

private theorem ec7940_1335_1_873 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1335_1_123 (ec7940_1335_1_366 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p) (Nat.add ec7940_1335_1_381 ec7940_1335_1_382) ec7940_1335_1_123 (ec7940_1335_1_366 p) (Nat.mul (nat_lit 3519) ec7940_1335_1_162) (Nat.mul (nat_lit 128) ec7940_1335_1_209) (ec7940_1335_1_559 p ec7940_1335_1_60 ec7940_1335_1_162 (nat_lit 3519) (ec7940_1335_1_558 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31224)) (ec7940_1335_1_715 p))) (ec7940_1335_1_560 p (ec7940_1335_1_349 p) ec7940_1335_1_209 (nat_lit 128) (ec7940_1335_1_553 p ec7940_1335_1_11 (ec7940_1335_1_349 p) ec7940_1335_1_189 (ec7940_1335_1_684 p))) (nat_lit 1) ((by decide +kernel)) (ec7940_1335_1_864 p)

private theorem ec7940_1335_1_874 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1335_1_165 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_750 p (nat_lit 1) (ec7940_1335_1_165 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1316372)) (ec7940_1335_1_867 p)

private theorem ec7940_1335_1_875 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)) (ec7940_1335_1_165 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_749 p (nat_lit 1) (ec7940_1335_1_165 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1316372)) (ec7940_1335_1_867 p)

private theorem ec7940_1335_1_876 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1335_1_60)) (Nat.mul (nat_lit 69) ec7940_1335_1_447) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_754 p ec7940_1335_1_60 ec7940_1335_1_447 (nat_lit 69) (ec7940_1335_1_869 p)

private theorem ec7940_1335_1_877 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1335_1_27) ec7940_1335_1_477 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1335_1_59 ec7940_1335_1_27)) (Nat.add ec7940_1335_1_461 ec7940_1335_1_477) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1335_1_752 p) ec7940_1335_1_59 ec7940_1335_1_27 ec7940_1335_1_461 ec7940_1335_1_477 (ec7940_1335_1_870 p)

private theorem ec7940_1335_1_878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 6143)) ec7940_1335_1_661) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_661 Bool.false (nat_lit 6143) (ec7940_1335_1_872 p)

private theorem ec7940_1335_1_879 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_593 p) (Nat.add ec7940_1335_1_193 ec7940_1335_1_278) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_599 p ec7940_1335_1_123 (ec7940_1335_1_366 p) ec7940_1335_1_193 ec7940_1335_1_278 (ec7940_1335_1_596 p ec7940_1335_1_60 ec7940_1335_1_150 (nat_lit 3519) (ec7940_1335_1_595 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956039680)) (ec7940_1335_1_723 p))) (ec7940_1335_1_600 p (ec7940_1335_1_349 p) ec7940_1335_1_274 (nat_lit 128) (ec7940_1335_1_594 p ec7940_1335_1_40 (ec7940_1335_1_349 p) (ec7940_1335_1_426 p) (ec7940_1335_1_591 p))) (ec7940_1335_1_873 p)

private theorem ec7940_1335_1_880 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_593 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec7940_1335_1_362) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_597 p ec7940_1335_1_362 Bool.true (nat_lit 65535) (ec7940_1335_1_879 p)

private theorem ec7940_1335_1_881 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_593 p) ec7940_1335_1_445 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_593 p) (Nat.add ec7940_1335_1_380 ec7940_1335_1_445) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_593 p) ec7940_1335_1_380 ec7940_1335_1_445 Bool.true Bool.true (ec7940_1335_1_880 p)

private theorem ec7940_1335_1_882 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add (nat_lit 0) ec7940_1335_1_446) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_756 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_60 (nat_lit 0) ec7940_1335_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1335_1_752 p)) (ec7940_1335_1_868 p)

private theorem ec7940_1335_1_883 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add (nat_lit 0) ec7940_1335_1_446) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_882 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_1335_1_884 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (ec7940_1335_1_347 p) ec7940_1335_1_571 → @LE.le Real Real.instLE (ec7940_1335_1_165 p) (ec7940_1335_1_347 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_437 ec7940_1335_1_571) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_757 p (ec7940_1335_1_165 p) (ec7940_1335_1_347 p) ec7940_1335_1_437 ec7940_1335_1_571 (ec7940_1335_1_874 p)

private theorem ec7940_1335_1_885 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) ec7940_1335_1_324 ec7940_1335_1_478 → @LT.lt Real Real.instLT ec7940_1335_1_99 ec7940_1335_1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_454 ec7940_1335_1_478) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_756 p ec7940_1335_1_99 ec7940_1335_1_324 ec7940_1335_1_454 ec7940_1335_1_478 (ec7940_1335_1_876 p)

private theorem ec7940_1335_1_886 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_1335_1_185 (ec7940_1335_1_103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_548 ec7940_1335_1_557) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_798 p (ec7940_1335_1_788 p)

private theorem ec7940_1335_1_887 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_687 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_662 ec7940_1335_1_687) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_662 ec7940_1335_1_687 Bool.false Bool.false (ec7940_1335_1_878 p)

private theorem ec7940_1335_1_888 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 81764)) ec7940_1335_1_453) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_453 Bool.true (nat_lit 81764) (ec7940_1335_1_883 p)

private theorem ec7940_1335_1_889 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_548 ec7940_1335_1_557) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_886 p (ec7940_1335_1_766 p)

private theorem ec7940_1335_1_890 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_593 p) (Nat.add ec7940_1335_1_380 ec7940_1335_1_445) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_881 p (ec7940_1335_1_597 p ec7940_1335_1_423 Bool.true (nat_lit 127) (ec7940_1335_1_599 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_1335_1_349 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_333 p) ec7940_1335_1_130) ec7940_1335_1_289 ec7940_1335_1_328 (ec7940_1335_1_596 p (ec7940_1335_1_349 p) ec7940_1335_1_272 (nat_lit 65536) (ec7940_1335_1_595 p ec7940_1335_1_40 (ec7940_1335_1_349 p) (ec7940_1335_1_426 p) (ec7940_1335_1_591 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1335_1_593 p) (ec7940_1335_1_333 p) ec7940_1335_1_130 ec7940_1335_1_187 ec7940_1335_1_208 (ec7940_1335_1_594 p ec7940_1335_1_22 (ec7940_1335_1_333 p) ec7940_1335_1_195 (ec7940_1335_1_693 p)) (ec7940_1335_1_619 p (nat_lit 1048576) (ec7940_1335_1_734 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec7940_1335_1_333 p)).2.1 (ec7940_1335_1_86 p ec7940_1335_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)))

private theorem ec7940_1335_1_891 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 6143)) ec7940_1335_1_657) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_657 Bool.false (nat_lit 6143) (ec7940_1335_1_889 p)

private theorem ec7940_1335_1_892 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1335_1_119 (ec7940_1335_1_333 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p) (Nat.add ec7940_1335_1_380 ec7940_1335_1_445) ec7940_1335_1_119 (ec7940_1335_1_333 p) (Nat.mul (nat_lit 753152) ec7940_1335_1_152) (ec7940_1335_1_132 ec7940_1335_1_22) (ec7940_1335_1_619 p (nat_lit 753152) (ec7940_1335_1_734 p)) (ec7940_1335_1_595 p ec7940_1335_1_22 (ec7940_1335_1_333 p) ec7940_1335_1_195 (ec7940_1335_1_693 p)) (nat_lit 127) ((by decide +kernel)) (ec7940_1335_1_890 p)

private theorem ec7940_1335_1_893 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1335_1_333 p) (ec7940_1335_1_327 p) → @LT.lt Real Real.instLT ec7940_1335_1_119 (ec7940_1335_1_327 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec7940_1335_1_119 (ec7940_1335_1_333 p) (ec7940_1335_1_327 p) (ec7940_1335_1_892 p)

private theorem ec7940_1335_1_894 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1335_1_119 (ec7940_1335_1_327 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_893 p (ec7940_1335_1_512 p)

private theorem ec7940_1335_1_895 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_615 p) (Nat.add ec7940_1335_1_199 ec7940_1335_1_260) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1335_1_615 p) ec7940_1335_1_119 (ec7940_1335_1_327 p) ec7940_1335_1_199 ec7940_1335_1_260 (ec7940_1335_1_617 p ec7940_1335_1_60 ec7940_1335_1_164 (nat_lit 753152) (ec7940_1335_1_613 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21088288)) (ec7940_1335_1_731 p))) (ec7940_1335_1_616 p ec7940_1335_1_37 (ec7940_1335_1_327 p) (ec7940_1335_1_502 p) (ec7940_1335_1_614 p)) (ec7940_1335_1_894 p)

private theorem ec7940_1335_1_896 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_615 p) (Nat.mul (Nat.succ (nat_lit 6)) ec7940_1335_1_344) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1335_1_615 p) ec7940_1335_1_344 Bool.true (nat_lit 6) (ec7940_1335_1_895 p)

private theorem ec7940_1335_1_897 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_476 p) (ec7940_1335_1_165 p)) (Nat.add ec7940_1335_1_582 ec7940_1335_1_442) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_755 p (ec7940_1335_1_476 p) (ec7940_1335_1_165 p) ec7940_1335_1_582 ec7940_1335_1_442 (ec7940_1335_1_749 p ec7940_1335_1_411 (ec7940_1335_1_476 p) (ec7940_1335_1_743 p) (ec7940_1335_1_775 p)) (ec7940_1335_1_875 p)

private theorem ec7940_1335_1_898 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_615 p) ec7940_1335_1_365 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_615 p) (Nat.add ec7940_1335_1_371 ec7940_1335_1_365) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_615 p) ec7940_1335_1_371 ec7940_1335_1_365 Bool.true Bool.false (ec7940_1335_1_896 p)

private theorem ec7940_1335_1_899 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_351 p) ec7940_1335_1_28) (Nat.add ec7940_1335_1_540 ec7940_1335_1_544) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_811 p (ec7940_1335_1_799 p)

private theorem ec7940_1335_1_900 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_615 p) (Nat.add ec7940_1335_1_371 ec7940_1335_1_365) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_898 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1335_1_615 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec7940_1335_1_327 p)) (ec7940_1335_1_419 p) ec7940_1335_1_279 ec7940_1335_1_207 (ec7940_1335_1_617 p (ec7940_1335_1_327 p) ec7940_1335_1_266 (nat_lit 7) (ec7940_1335_1_613 p ec7940_1335_1_37 (ec7940_1335_1_327 p) (ec7940_1335_1_502 p) (ec7940_1335_1_614 p))) (ec7940_1335_1_616 p ec7940_1335_1_16 (ec7940_1335_1_419 p) ec7940_1335_1_196 (ec7940_1335_1_704 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_1335_1_419 p) (ec7940_1335_1_327 p) Bool.false (nat_lit 7) (nat_lit 0) (ec7940_1335_1_440 p)))

private theorem ec7940_1335_1_901 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1335_1_349 p) (ec7940_1335_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_490 ec7940_1335_1_569) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_845 p (ec7940_1335_1_785 p)

private theorem ec7940_1335_1_902 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_490 ec7940_1335_1_569) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_901 p (ec7940_1335_1_303 p)

private theorem ec7940_1335_1_903 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1335_1_118 (ec7940_1335_1_419 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p) (Nat.add ec7940_1335_1_371 ec7940_1335_1_365) ec7940_1335_1_118 (ec7940_1335_1_419 p) (Nat.mul (nat_lit 5272064) ec7940_1335_1_163) (ec7940_1335_1_122 ec7940_1335_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1335_1_615 p) ec7940_1335_1_60 ec7940_1335_1_163 (nat_lit 5272064) (ec7940_1335_1_616 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21088288)) (ec7940_1335_1_731 p))) (ec7940_1335_1_613 p ec7940_1335_1_16 (ec7940_1335_1_419 p) ec7940_1335_1_196 (ec7940_1335_1_704 p)) (nat_lit 0) ((by decide +kernel)) (ec7940_1335_1_900 p)

private theorem ec7940_1335_1_904 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1335_1_419 p) (ec7940_1335_1_408 p) → @LT.lt Real Real.instLT ec7940_1335_1_118 (ec7940_1335_1_408 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec7940_1335_1_118 (ec7940_1335_1_419 p) (ec7940_1335_1_408 p) (ec7940_1335_1_903 p)

private theorem ec7940_1335_1_905 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1335_1_118 (ec7940_1335_1_408 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_904 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1335_1_408 p) (ec7940_1335_1_419 p) (ec7940_1335_1_359 p))

private theorem ec7940_1335_1_906 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 1023)) ec7940_1335_1_653) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_653 Bool.false (nat_lit 1023) (ec7940_1335_1_902 p)

private theorem ec7940_1335_1_907 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_584 p) (Nat.add ec7940_1335_1_188 ec7940_1335_1_190) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_587 p ec7940_1335_1_118 (ec7940_1335_1_408 p) ec7940_1335_1_188 ec7940_1335_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1335_1_584 p) ec7940_1335_1_60 ec7940_1335_1_177 (nat_lit 5272064) (ec7940_1335_1_583 p (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21088264)) (ec7940_1335_1_722 p))) (ec7940_1335_1_581 p ec7940_1335_1_3 (ec7940_1335_1_408 p) ec7940_1335_1_200 (ec7940_1335_1_692 p)) (ec7940_1335_1_905 p)

private theorem ec7940_1335_1_908 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_584 p) ec7940_1335_1_277 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_584 p) (Nat.add ec7940_1335_1_331 ec7940_1335_1_277) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_588 p ec7940_1335_1_331 ec7940_1335_1_277 Bool.true Bool.true (ec7940_1335_1_907 p)

private theorem ec7940_1335_1_909 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1335_1_165 p) (ec7940_1335_1_347 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_437 ec7940_1335_1_571) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_884 p (ec7940_1335_1_749 p ec7940_1335_1_376 (ec7940_1335_1_347 p) (ec7940_1335_1_733 p) (ec7940_1335_1_778 p))

private theorem ec7940_1335_1_910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_702 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_655 ec7940_1335_1_702) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_655 ec7940_1335_1_702 Bool.false Bool.false (ec7940_1335_1_906 p)

private theorem ec7940_1335_1_911 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_584 p) (Nat.add ec7940_1335_1_331 ec7940_1335_1_277) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_908 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1335_1_584 p) ec7940_1335_1_197 Bool.true (nat_lit 5272050) (ec7940_1335_1_587 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_60 (nat_lit 0) ec7940_1335_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1335_1_584 p)) (ec7940_1335_1_732 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec7940_1335_1_912 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1335_1_417 p) (ec7940_1335_1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_507 ec7940_1335_1_524) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_831 p (ec7940_1335_1_813 p)

private theorem ec7940_1335_1_913 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_507 ec7940_1335_1_524) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_912 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1335_1_408 p) (ec7940_1335_1_419 p) (ec7940_1335_1_359 p))

private theorem ec7940_1335_1_914 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_584 p) (Nat.add ec7940_1335_1_346 ec7940_1335_1_420) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_588 p ec7940_1335_1_346 ec7940_1335_1_420 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1335_1_584 p) ec7940_1335_1_116 ec7940_1335_1_117 ec7940_1335_1_259 ec7940_1335_1_221 (ec7940_1335_1_583 p ec7940_1335_1_42 ec7940_1335_1_116 (ec7940_1335_1_492 p) (ec7940_1335_1_580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1335_1_584 p) ec7940_1335_1_60 ec7940_1335_1_142 (nat_lit 13) (ec7940_1335_1_732 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec7940_1335_1_116 ec7940_1335_1_117 ec7940_1335_1_335)) (ec7940_1335_1_911 p)

private theorem ec7940_1335_1_915 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1335_1_351 p) (ec7940_1335_1_349 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_539 ec7940_1335_1_491) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_812 p (ec7940_1335_1_836 p)

private theorem ec7940_1335_1_916 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_539 ec7940_1335_1_491) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_915 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1335_1_327 p) (ec7940_1335_1_333 p) (ec7940_1335_1_176 p))

private theorem ec7940_1335_1_917 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 1023)) ec7940_1335_1_634) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_634 Bool.false (nat_lit 1023) (ec7940_1335_1_913 p)

private theorem ec7940_1335_1_918 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_1335_1_116 (ec7940_1335_1_408 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p) (Nat.add ec7940_1335_1_346 ec7940_1335_1_420) ec7940_1335_1_116 (ec7940_1335_1_408 p) (ec7940_1335_1_102 ec7940_1335_1_42) (ec7940_1335_1_133 ec7940_1335_1_3) (ec7940_1335_1_581 p ec7940_1335_1_42 ec7940_1335_1_116 (ec7940_1335_1_492 p) (ec7940_1335_1_580 p)) (ec7940_1335_1_583 p ec7940_1335_1_3 (ec7940_1335_1_408 p) ec7940_1335_1_200 (ec7940_1335_1_692 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec7940_1335_1_914 p)

private theorem ec7940_1335_1_919 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1335_1_547 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_476 p) (ec7940_1335_1_165 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_576 ec7940_1335_1_650) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_761 p (ec7940_1335_1_547 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_476 p) (ec7940_1335_1_165 p)) ec7940_1335_1_576 ec7940_1335_1_650 (ec7940_1335_1_750 p ec7940_1335_1_406 (ec7940_1335_1_547 p) (ec7940_1335_1_739 p) (ec7940_1335_1_776 p)) (ec7940_1335_1_897 p)

private theorem ec7940_1335_1_920 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 1023)) ec7940_1335_1_632) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_632 Bool.false (nat_lit 1023) (ec7940_1335_1_916 p)

private theorem ec7940_1335_1_921 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_635 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_646 ec7940_1335_1_635) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_646 ec7940_1335_1_635 Bool.false Bool.false (ec7940_1335_1_917 p)

private theorem ec7940_1335_1_922 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_640 p) (Nat.add ec7940_1335_1_232 ec7940_1335_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1335_1_640 p) ec7940_1335_1_116 (ec7940_1335_1_408 p) ec7940_1335_1_232 ec7940_1335_1_159 (ec7940_1335_1_644 p ec7940_1335_1_7 ec7940_1335_1_116 (ec7940_1335_1_427 p) (ec7940_1335_1_721 p)) (ec7940_1335_1_744 p) (ec7940_1335_1_918 p)

private theorem ec7940_1335_1_923 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1335_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec7940_1335_1_317) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_546 ec7940_1335_1_480) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_810 p (ec7940_1335_1_859 p)

private theorem ec7940_1335_1_924 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_546 ec7940_1335_1_480) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_923 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 7) (nat_lit 256) (nat_lit 718) (nat_lit 719) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec7940_1335_1_925 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 3)) ec7940_1335_1_633) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_633 Bool.false (nat_lit 3) (ec7940_1335_1_924 p)

private theorem ec7940_1335_1_926 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_640 p) (Nat.add ec7940_1335_1_412 ec7940_1335_1_321) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_640 p) ec7940_1335_1_412 ec7940_1335_1_321 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1335_1_640 p) (ec7940_1335_1_460 p) (ec7940_1335_1_450 p) ec7940_1335_1_250 ec7940_1335_1_320 (ec7940_1335_1_644 p ec7940_1335_1_33 (ec7940_1335_1_460 p) (ec7940_1335_1_497 p) (ec7940_1335_1_647 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1335_1_640 p) (ec7940_1335_1_408 p) ec7940_1335_1_116 ec7940_1335_1_159 ec7940_1335_1_211 (ec7940_1335_1_744 p) (ec7940_1335_1_639 p ec7940_1335_1_7 ec7940_1335_1_116 (ec7940_1335_1_427 p) (ec7940_1335_1_721 p))) (ec7940_1335_1_421 p)) (ec7940_1335_1_922 p)

private theorem ec7940_1335_1_927 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_669 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_641 ec7940_1335_1_669) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_641 ec7940_1335_1_669 Bool.false Bool.false (ec7940_1335_1_925 p)

private theorem ec7940_1335_1_928 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_417 p) ec7940_1335_1_329) (Nat.add ec7940_1335_1_504 ec7940_1335_1_474) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_830 p (ec7940_1335_1_862 p)

private theorem ec7940_1335_1_929 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1335_1_27 ec7940_1335_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_506 ec7940_1335_1_479) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_840 p (ec7940_1335_1_843 p)

private theorem ec7940_1335_1_930 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_506 ec7940_1335_1_479) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_929 p ec7940_1335_1_113

private theorem ec7940_1335_1_931 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1335_1_460 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1335_1_408 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p) (Nat.add ec7940_1335_1_412 ec7940_1335_1_321) (ec7940_1335_1_460 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1335_1_408 p)) (ec7940_1335_1_112 ec7940_1335_1_33) (Nat.mul (nat_lit 2) ec7940_1335_1_146) (ec7940_1335_1_639 p ec7940_1335_1_33 (ec7940_1335_1_460 p) (ec7940_1335_1_497 p) (ec7940_1335_1_647 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1335_1_640 p) (ec7940_1335_1_408 p) ec7940_1335_1_146 (nat_lit 2) (ec7940_1335_1_644 p (nat_lit 1) (ec7940_1335_1_408 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec7940_1335_1_738 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec7940_1335_1_926 p)

private theorem ec7940_1335_1_932 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 6143)) ec7940_1335_1_623) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_623 Bool.false (nat_lit 6143) (ec7940_1335_1_930 p)

private theorem ec7940_1335_1_933 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_1335_1_323 ec7940_1335_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_483 ec7940_1335_1_511) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_871 p (ec7940_1335_1_832 p)

private theorem ec7940_1335_1_934 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_483 ec7940_1335_1_511) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_933 p ec7940_1335_1_246

private theorem ec7940_1335_1_935 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_699 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_629 ec7940_1335_1_699) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_629 ec7940_1335_1_699 Bool.false Bool.false (ec7940_1335_1_932 p)

private theorem ec7940_1335_1_936 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_668 ec7940_1335_1_670) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_866 p (ec7940_1335_1_846 p)

private theorem ec7940_1335_1_937 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 143)) ec7940_1335_1_624) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_624 Bool.false (nat_lit 143) (ec7940_1335_1_934 p)

private theorem ec7940_1335_1_938 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1335_1_59 ec7940_1335_1_27)) (Nat.add ec7940_1335_1_461 ec7940_1335_1_477) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_877 p (ec7940_1335_1_842 p)

private theorem ec7940_1335_1_939 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1335_1_25 ec7940_1335_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_464 ec7940_1335_1_451) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_863 p (ec7940_1335_1_858 p)

private theorem ec7940_1335_1_940 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_464 ec7940_1335_1_451) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_939 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec7940_1335_1_941 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_659 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_628 ec7940_1335_1_659) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_628 ec7940_1335_1_659 Bool.false Bool.false (ec7940_1335_1_937 p)

private theorem ec7940_1335_1_942 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 36863)) ec7940_1335_1_612) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_612 Bool.false (nat_lit 36863) (ec7940_1335_1_940 p)

private theorem ec7940_1335_1_943 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1335_1_752 p) ec7940_1335_1_26 ec7940_1335_1_590 → @Eq Real ec7940_1335_1_26 ec7940_1335_1_225 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_621 ec7940_1335_1_590) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_758 p ec7940_1335_1_225 ec7940_1335_1_26 ec7940_1335_1_621 ec7940_1335_1_590 (ec7940_1335_1_938 p)

private theorem ec7940_1335_1_944 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1335_1_476 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_417 p) ec7940_1335_1_329) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_585 ec7940_1335_1_625) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_757 p (ec7940_1335_1_476 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_417 p) ec7940_1335_1_329) ec7940_1335_1_585 ec7940_1335_1_625 (ec7940_1335_1_750 p ec7940_1335_1_411 (ec7940_1335_1_476 p) (ec7940_1335_1_743 p) (ec7940_1335_1_775 p)) (ec7940_1335_1_928 p)

private theorem ec7940_1335_1_945 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1335_1_99 ec7940_1335_1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_454 ec7940_1335_1_478) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_885 p (ec7940_1335_1_861 p)

private theorem ec7940_1335_1_946 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_454 ec7940_1335_1_478) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_945 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec7940_1335_1_947 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1335_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_351 p) ec7940_1335_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_520 ec7940_1335_1_654) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_824 p (ec7940_1335_1_899 p)

private theorem ec7940_1335_1_948 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec7940_1335_1_460 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec7940_1335_1_408 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_47 (nat_lit 1) (ec7940_1335_1_460 p) (ec7940_1335_1_408 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_626 p) (Nat.add ec7940_1335_1_191 ec7940_1335_1_475) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_460 p) (nat_lit 0) ec7940_1335_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_1335_1_645 p)) (ec7940_1335_1_648 p ec7940_1335_1_49 (ec7940_1335_1_460 p) (ec7940_1335_1_500 p) (ec7940_1335_1_643 p)) (nat_lit 0) ((by decide +kernel)) (ec7940_1335_1_649 p ec7940_1335_1_191 ec7940_1335_1_475 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1335_1_645 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_408 p) (nat_lit 0) ec7940_1335_1_145 (ec7940_1335_1_651 p) (ec7940_1335_1_642 p (nat_lit 1) (ec7940_1335_1_408 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1335_1_737 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1335_1_404 p)).1) (ec7940_1335_1_649 p ec7940_1335_1_275 ec7940_1335_1_409 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1335_1_645 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_116 (nat_lit 0) ec7940_1335_1_223 (ec7940_1335_1_651 p) (ec7940_1335_1_642 p ec7940_1335_1_19 ec7940_1335_1_116 (ec7940_1335_1_435 p) (ec7940_1335_1_720 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339 (Nat.add ec7940_1335_1_241 ec7940_1335_1_307) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_116 (nat_lit 0) (ec7940_1335_1_58 ec7940_1335_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1335_1_392) (ec7940_1335_1_401 ec7940_1335_1_9 ec7940_1335_1_116 ec7940_1335_1_217 ec7940_1335_1_398) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1335_1_392 ec7940_1335_1_241 ec7940_1335_1_307 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1335_1_392 ec7940_1335_1_149 Bool.true (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1335_1_392 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_60 (nat_lit 0) ec7940_1335_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1335_1_392) (ec7940_1335_1_390 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) ec7940_1335_1_609) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1335_1_392 ec7940_1335_1_117 ec7940_1335_1_116 ec7940_1335_1_171 ec7940_1335_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1335_1_392 ec7940_1335_1_60 ec7940_1335_1_76 (nat_lit 13) (ec7940_1335_1_401 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) ec7940_1335_1_609)) (ec7940_1335_1_390 ec7940_1335_1_9 ec7940_1335_1_116 ec7940_1335_1_217 ec7940_1335_1_398) ec7940_1335_1_335)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1335_1_645 p) (ec7940_1335_1_450 p) (ec7940_1335_1_460 p) ec7940_1335_1_319 ec7940_1335_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1335_1_645 p) (ec7940_1335_1_408 p) ec7940_1335_1_116 ec7940_1335_1_136 ec7940_1335_1_204 (ec7940_1335_1_648 p (nat_lit 1) (ec7940_1335_1_408 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1335_1_737 p)) (ec7940_1335_1_648 p ec7940_1335_1_19 ec7940_1335_1_116 (ec7940_1335_1_435 p) (ec7940_1335_1_720 p))) (ec7940_1335_1_642 p ec7940_1335_1_49 (ec7940_1335_1_460 p) (ec7940_1335_1_500 p) (ec7940_1335_1_643 p)) (ec7940_1335_1_421 p))))) (ec7940_1335_1_931 p)

private theorem ec7940_1335_1_949 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1335_1_26 ec7940_1335_1_225 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_621 ec7940_1335_1_590) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_943 p (ec7940_1335_1_749 p ec7940_1335_1_416 ec7940_1335_1_26 (ec7940_1335_1_745 p) (ec7940_1335_1_751 p))

private theorem ec7940_1335_1_950 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_621 ec7940_1335_1_590) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_949 p ec7940_1335_1_244

private theorem ec7940_1335_1_951 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 1184)) ec7940_1335_1_618) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_618 Bool.true (nat_lit 1184) (ec7940_1335_1_946 p)

private theorem ec7940_1335_1_952 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_520 ec7940_1335_1_654) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_947 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec7940_1335_1_419 p) (ec7940_1335_1_327 p) Bool.false (nat_lit 7) (nat_lit 1) (ec7940_1335_1_440 p) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_333 p) (ec7940_1335_1_327 p) ((ec7940_1335_1_295 p).1 (ec7940_1335_1_769 p)) (ec7940_1335_1_512 p)))

private theorem ec7940_1335_1_953 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 6143)) ec7940_1335_1_678) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_678 Bool.false (nat_lit 6143) (ec7940_1335_1_950 p)

private theorem ec7940_1335_1_954 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_622 ec7940_1335_1_714) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_622 ec7940_1335_1_714 Bool.true Bool.false (ec7940_1335_1_951 p)

private theorem ec7940_1335_1_955 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 1023)) ec7940_1335_1_680) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_680 Bool.false (nat_lit 1023) (ec7940_1335_1_952 p)

private theorem ec7940_1335_1_956 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_620 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_679 ec7940_1335_1_620) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_679 ec7940_1335_1_620 Bool.false Bool.false (ec7940_1335_1_953 p)

private theorem ec7940_1335_1_957 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_703 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_682 ec7940_1335_1_703) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_682 ec7940_1335_1_703 Bool.false Bool.false (ec7940_1335_1_955 p)

private theorem ec7940_1335_1_958 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_641 ec7940_1335_1_669) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_927 p (ec7940_1335_1_823 p)

private theorem ec7940_1335_1_959 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_628 ec7940_1335_1_659) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_941 p (ec7940_1335_1_891 p)

private theorem ec7940_1335_1_960 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_646 ec7940_1335_1_635) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_921 p (ec7940_1335_1_920 p)

private theorem ec7940_1335_1_961 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_728 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_694 ec7940_1335_1_728) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_694 ec7940_1335_1_728 Bool.false Bool.false (ec7940_1335_1_960 p)

private theorem ec7940_1335_1_962 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_655 ec7940_1335_1_702) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_910 p (ec7940_1335_1_958 p)

private theorem ec7940_1335_1_963 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_622 ec7940_1335_1_714) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_954 p (ec7940_1335_1_936 p)

private theorem ec7940_1335_1_964 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_585 ec7940_1335_1_625) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_944 p (ec7940_1335_1_948 p)

private theorem ec7940_1335_1_965 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.mul (Nat.succ (nat_lit 1023)) ec7940_1335_1_681) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_759 p ec7940_1335_1_681 Bool.false (nat_lit 1023) (ec7940_1335_1_964 p)

private theorem ec7940_1335_1_966 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_679 ec7940_1335_1_620) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_956 p (ec7940_1335_1_942 p)

private theorem ec7940_1335_1_967 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_469 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_683 ec7940_1335_1_469) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_683 ec7940_1335_1_469 Bool.false Bool.true (ec7940_1335_1_965 p)

private theorem ec7940_1335_1_968 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_724 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_706 ec7940_1335_1_724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_706 ec7940_1335_1_724 Bool.false Bool.false (ec7940_1335_1_966 p)

private theorem ec7940_1335_1_969 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_629 ec7940_1335_1_699) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_935 p (ec7940_1335_1_959 p)

private theorem ec7940_1335_1_970 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_683 ec7940_1335_1_469) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_967 p (ec7940_1335_1_888 p)

private theorem ec7940_1335_1_971 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_729 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_695 ec7940_1335_1_729) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_695 ec7940_1335_1_729 Bool.true Bool.true (ec7940_1335_1_970 p)

private theorem ec7940_1335_1_972 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_694 ec7940_1335_1_728) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_961 p (ec7940_1335_1_962 p)

private theorem ec7940_1335_1_973 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_706 ec7940_1335_1_724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_968 p (ec7940_1335_1_969 p)

private theorem ec7940_1335_1_974 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_747 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_742 ec7940_1335_1_747) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_742 ec7940_1335_1_747 Bool.false Bool.false (ec7940_1335_1_973 p)

private theorem ec7940_1335_1_975 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_695 ec7940_1335_1_729) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_971 p (ec7940_1335_1_963 p)

private theorem ec7940_1335_1_976 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_741 ec7940_1335_1_740) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_741 ec7940_1335_1_740 Bool.true Bool.false (ec7940_1335_1_975 p)

private theorem ec7940_1335_1_977 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_741 ec7940_1335_1_740) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_976 p (ec7940_1335_1_972 p)

private theorem ec7940_1335_1_978 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) ec7940_1335_1_772 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1335_1_752 p) (Nat.add ec7940_1335_1_770 ec7940_1335_1_772) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_760 p ec7940_1335_1_770 ec7940_1335_1_772 Bool.true Bool.false (ec7940_1335_1_977 p)

private theorem ec7940_1335_1_979 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1335_1_542 p) (ec7940_1335_1_336 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_336 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_542 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1335_1_542 p) (ec7940_1335_1_336 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec7940_1335_1_336 p) (ec7940_1335_1_542 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec7940_1335_1_542 p) (ec7940_1335_1_336 p) h) (ec7940_1335_1_337 p).1

private theorem ec7940_1335_1_980 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1335_1_542 p) (ec7940_1335_1_336 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_543 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1335_1_542 p) (ec7940_1335_1_336 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_549 p) (ec7940_1335_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_550 p) (ec7940_1335_1_549 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_358 p) (ec7940_1335_1_550 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1335_1_326 p) (ec7940_1335_1_358 p) (ec7940_1335_1_86 p ec7940_1335_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 8))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1335_1_358 p) (ec7940_1335_1_326 p) (ec7940_1335_1_342 p))) (ec7940_1335_1_979 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1335_1_550 p) (ec7940_1335_1_549 p) (ec7940_1335_1_677 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1335_1_549 p) (ec7940_1335_1_543 p) (ec7940_1335_1_496 p))

private theorem ec7940_1335_1_981 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1335_1_542 p) (ec7940_1335_1_336 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1335_1_542 p) (ec7940_1335_1_336 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p) (Nat.add ec7940_1335_1_770 ec7940_1335_1_772) (ec7940_1335_1_978 p (ec7940_1335_1_974 p (ec7940_1335_1_760 p ec7940_1335_1_719 ec7940_1335_1_735 Bool.false Bool.false (ec7940_1335_1_887 p (ec7940_1335_1_759 p ec7940_1335_1_685 Bool.false (nat_lit 1023) (ec7940_1335_1_919 p ((ec7940_1335_1_536 p).2.2.2.2.2.1 (ec7940_1335_1_980 p h))))) (ec7940_1335_1_957 p (ec7940_1335_1_760 p ec7940_1335_1_672 ec7940_1335_1_636 Bool.false Bool.false (ec7940_1335_1_759 p ec7940_1335_1_671 Bool.false (nat_lit 1023) (ec7940_1335_1_803 p (ec7940_1335_1_64 (ec7940_1335_1_326 p) (ec7940_1335_1_543 p) ((ec7940_1335_1_296 p).1 (ec7940_1335_1_769 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p) (Nat.add ec7940_1335_1_567 ec7940_1335_1_579) (ec7940_1335_1_326 p) (ec7940_1335_1_543 p) (ec7940_1335_1_240 ec7940_1335_1_18) (ec7940_1335_1_238 ec7940_1335_1_79) (ec7940_1335_1_707 p ec7940_1335_1_18 (ec7940_1335_1_326 p) (ec7940_1335_1_397 p) (ec7940_1335_1_773 p)) (ec7940_1335_1_709 p ec7940_1335_1_79 (ec7940_1335_1_543 p) (ec7940_1335_1_658 p) (ec7940_1335_1_762 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec7940_1335_1_712 p ec7940_1335_1_567 ec7940_1335_1_579 Bool.false Bool.true (ec7940_1335_1_712 p ec7940_1335_1_378 ec7940_1335_1_425 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1335_1_711 p) (ec7940_1335_1_326 p) (ec7940_1335_1_358 p) ec7940_1335_1_280 ec7940_1335_1_263 (ec7940_1335_1_709 p ec7940_1335_1_18 (ec7940_1335_1_326 p) (ec7940_1335_1_397 p) (ec7940_1335_1_773 p)) (ec7940_1335_1_707 p (nat_lit 1) (ec7940_1335_1_358 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1335_1_774 p)) (ec7940_1335_1_342 p)) (ec7940_1335_1_713 p (ec7940_1335_1_550 p) (ec7940_1335_1_549 p) ec7940_1335_1_315 ec7940_1335_1_302 (ec7940_1335_1_709 p ec7940_1335_1_173 (ec7940_1335_1_550 p) (ec7940_1335_1_689 p) (ec7940_1335_1_710 p)) (ec7940_1335_1_707 p ec7940_1335_1_31 (ec7940_1335_1_549 p) (ec7940_1335_1_537 p) (ec7940_1335_1_771 p)) (ec7940_1335_1_677 p))) (ec7940_1335_1_712 p ec7940_1335_1_414 ec7940_1335_1_410 Bool.false Bool.true (ec7940_1335_1_713 p (ec7940_1335_1_549 p) (ec7940_1335_1_543 p) ec7940_1335_1_301 ec7940_1335_1_305 (ec7940_1335_1_709 p ec7940_1335_1_31 (ec7940_1335_1_549 p) (ec7940_1335_1_537 p) (ec7940_1335_1_771 p)) (ec7940_1335_1_707 p ec7940_1335_1_79 (ec7940_1335_1_543 p) (ec7940_1335_1_658 p) (ec7940_1335_1_762 p)) (ec7940_1335_1_496 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1335_1_711 p) (ec7940_1335_1_358 p) (ec7940_1335_1_550 p) ec7940_1335_1_273 ec7940_1335_1_318 (ec7940_1335_1_709 p (nat_lit 1) (ec7940_1335_1_358 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1335_1_774 p)) (ec7940_1335_1_707 p ec7940_1335_1_173 (ec7940_1335_1_550 p) (ec7940_1335_1_689 p) (ec7940_1335_1_710 p)) (ec7940_1335_1_979 p h)))))))) (ec7940_1335_1_759 p ec7940_1335_1_631 Bool.false (nat_lit 1023) (ec7940_1335_1_909 p (ec7940_1335_1_64 (ec7940_1335_1_77 p) (ec7940_1335_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_1335_1_77 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1335_1_77 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec7940_1335_1_543 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec7940_1335_1_536 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1335_1_449 p)).1) (ec7940_1335_1_980 p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec7940_1335_1_85 (ec7940_1335_1_577 p) (Nat.add ec7940_1335_1_330 ec7940_1335_1_322) (ec7940_1335_1_77 p) (ec7940_1335_1_325 p) ec7940_1335_1_258 ec7940_1335_1_204 (ec7940_1335_1_603 p ec7940_1335_1_49 (ec7940_1335_1_77 p) (ec7940_1335_1_538 p) (ec7940_1335_1_604 p)) (ec7940_1335_1_602 p ec7940_1335_1_19 (ec7940_1335_1_325 p) (ec7940_1335_1_386 p) (ec7940_1335_1_696 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1335_1_601 p) ec7940_1335_1_330 ec7940_1335_1_322 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1335_1_601 p) (ec7940_1335_1_77 p) (ec7940_1335_1_356 p) ec7940_1335_1_252 ec7940_1335_1_145 (ec7940_1335_1_602 p ec7940_1335_1_49 (ec7940_1335_1_77 p) (ec7940_1335_1_538 p) (ec7940_1335_1_604 p)) (ec7940_1335_1_603 p (nat_lit 1) (ec7940_1335_1_356 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1335_1_727 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1335_1_35 p) (ec7940_1335_1_338 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.base_bound p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_126 (ec7940_1335_1_35 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340 (Nat.add ec7940_1335_1_237 ec7940_1335_1_306) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_126 (nat_lit 0) (ec7940_1335_1_72 ec7940_1335_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1335_1_385) (ec7940_1335_1_391 ec7940_1335_1_5 ec7940_1335_1_126 ec7940_1335_1_201 ec7940_1335_1_400) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1335_1_385 ec7940_1335_1_237 ec7940_1335_1_306 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1335_1_385 ec7940_1335_1_174 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1335_1_385 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1335_1_60 (nat_lit 0) ec7940_1335_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1335_1_385) (ec7940_1335_1_394 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec7940_1335_1_608) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1335_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1335_1_60) ec7940_1335_1_126 ec7940_1335_1_137 ec7940_1335_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1335_1_385 ec7940_1335_1_60 ec7940_1335_1_84 (nat_lit 100) (ec7940_1335_1_391 (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec7940_1335_1_608)) (ec7940_1335_1_394 ec7940_1335_1_5 ec7940_1335_1_126 ec7940_1335_1_201 ec7940_1335_1_400) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1335_1_126 ec7940_1335_1_60 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1335_1_52))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_1335_1_52 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base_ge p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1335_1_601 p) (ec7940_1335_1_356 p) (ec7940_1335_1_325 p) ec7940_1335_1_136 ec7940_1335_1_223 (ec7940_1335_1_602 p (nat_lit 1) (ec7940_1335_1_356 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1335_1_727 p)) (ec7940_1335_1_603 p ec7940_1335_1_19 (ec7940_1335_1_325 p) (ec7940_1335_1_386 p) (ec7940_1335_1_696 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1335_1_325 p)).2))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem capacity :
    ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 16) := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec7940_1335_1_542 p) (ec7940_1335_1_336 p)) (ec7940_1335_1_981 p))

private theorem ec7940_1890_1_12 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)).1

private theorem ec7940_1890_1_17 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1890_1_12 p).2

private theorem ec7940_1890_1_38 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_1890_1_19) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_1890_1_19 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1890_1_19

private theorem ec7940_1890_1_43 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_1890_1_34 p)

private theorem ec7940_1890_1_47 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec7940_1890_1_34 p)

private theorem ec7940_1890_1_48 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_34 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1890_1_34 p)

private theorem ec7940_1890_1_60 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1890_1_34 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1890_1_34 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1890_1_34 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_34 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LE.le Real Real.instLE (ec7940_1890_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1890_1_34 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec7940_1890_1_34 p)

private theorem ec7940_1890_1_80 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_1890_1_1 p)) (@Nat.cast Real Real.instNatCast (ec7940_1890_1_6 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_1890_1_1 p) (ec7940_1890_1_6 p) (ec7940_1890_1_17 p).1

private theorem ec7940_1890_1_88 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec7940_1890_1_19) (@Nat.cast Real Real.instNatCast (ec7940_1890_1_1 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_1890_1_19 (ec7940_1890_1_1 p) (ec7940_1890_1_12 p).1

private theorem ec7940_1890_1_93 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1890_1_34 p) ec7940_1890_1_29)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1890_1_34 p) ec7940_1890_1_29)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1890_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_34 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LE.le Real Real.instLE (ec7940_1890_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1890_1_34 p) ec7940_1890_1_29) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1890_1_60 p ec7940_1890_1_29 ((by decide +kernel))).2

private theorem ec7940_1890_1_101 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_96 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_96 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1890_1_96 p)

private theorem ec7940_1890_1_140 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121

private theorem ec7940_1890_1_143 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122

private theorem ec7940_1890_1_146 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122 ec7940_1890_1_30 ec7940_1890_1_122 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122

private theorem ec7940_1890_1_149 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122

private theorem ec7940_1890_1_150 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121 ec7940_1890_1_20 ec7940_1890_1_121 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121

private theorem ec7940_1890_1_151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LT.lt Real Real.instLT (ec7940_1890_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_112 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_1890_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LE.le Real Real.instLE (ec7940_1890_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_112 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1890_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LE.le Real Real.instLE (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_112 p) → @LE.le Real Real.instLE (ec7940_1890_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_36 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_112 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_36 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_112 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)

private theorem ec7940_1890_1_152 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121

private theorem ec7940_1890_1_158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LE.le Real Real.instLE (ec7940_1890_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_112 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1890_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LE.le Real Real.instLE (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_112 p) → @LE.le Real Real.instLE (ec7940_1890_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_36 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_112 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_36 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_112 p)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1890_1_151 p).2.2.2.2

private theorem ec7940_1890_1_172 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec7940_1890_1_166 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1890_1_166 p))) (ec7940_1890_1_166 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1890_1_166 p)

private theorem ec7940_1890_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1890_1_166 p))) (ec7940_1890_1_166 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1890_1_172 p).2

private theorem ec7940_1890_1_187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_183 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_183 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1890_1_183 p)

private theorem ec7940_1890_1_203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_201 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_201 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1890_1_201 p)

private theorem ec7940_1890_1_204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (y a b c : Real), @Eq Real (ec7940_1890_1_201 p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_201 p) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1890_1_201 p)

private theorem ec7940_1890_1_205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_201 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_201 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_1890_1_201 p)

private theorem ec7940_1890_1_217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_201 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LT.lt Real Real.instLT (ec7940_1890_1_201 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1890_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_201 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1890_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_1890_1_201 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_201 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LE.le Real Real.instLE (ec7940_1890_1_201 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1890_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_201 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1890_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1890_1_201 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_34 p) → @LE.le Real Real.instLE (ec7940_1890_1_34 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_201 p) → @LE.le Real Real.instLE (ec7940_1890_1_201 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_34 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_201 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_34 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_201 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)

private theorem ec7940_1890_1_232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_1890_1_230 p)

private theorem ec7940_1890_1_234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec7940_1890_1_229 p)) (ec7940_1890_1_229 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_1890_1_229 p)

private theorem ec7940_1890_1_251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_230 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_230 p) → @LT.lt Real Real.instLT (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1890_1_230 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1890_1_230 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_230 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_230 p) → @LE.le Real Real.instLE (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1890_1_230 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1890_1_230 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_230 p) → @LE.le Real Real.instLE (ec7940_1890_1_230 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1890_1_36 p) → @LE.le Real Real.instLE (ec7940_1890_1_36 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_230 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_36 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_230 p) (ec7940_1890_1_36 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_230 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_36 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1890_1_230 p) (ec7940_1890_1_36 p)

private theorem ec7940_1890_1_262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_261 p) (ec7940_1890_1_261 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1890_1_261 p)

private theorem ec7940_1890_1_269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1890_1_195 p) (ec7940_1890_1_173 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec7940_1890_1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_195 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec7940_1890_1_195 p) (ec7940_1890_1_173 p)).2.2.1

private theorem ec7940_1890_1_270 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122 ec7940_1890_1_3 ec7940_1890_1_78 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122 ec7940_1890_1_3 ec7940_1890_1_62 ec7940_1890_1_78 ec7940_1890_1_146

private theorem ec7940_1890_1_272 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121 ec7940_1890_1_5 ec7940_1890_1_76 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121 ec7940_1890_1_5 ec7940_1890_1_55 ec7940_1890_1_76 ec7940_1890_1_150

private theorem ec7940_1890_1_274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_273 p) (ec7940_1890_1_273 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1890_1_273 p)

private theorem ec7940_1890_1_284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_282 p) (ec7940_1890_1_282 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1890_1_282 p)

private theorem ec7940_1890_1_303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_46 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p)

private theorem ec7940_1890_1_304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_46 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p)

private theorem ec7940_1890_1_306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p)

private theorem ec7940_1890_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p) ec7940_1890_1_46 (ec7940_1890_1_299 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p)

private theorem ec7940_1890_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_201 p) ec7940_1890_1_37) (ec7940_1890_1_148 p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_201 p) (ec7940_1890_1_148 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_1890_1_201 p) ec7940_1890_1_37 (ec7940_1890_1_148 p) (ec7940_1890_1_148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_1890_1_148 p))

private theorem ec7940_1890_1_342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_275 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_276 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1890_1_275 p) (ec7940_1890_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec7940_1890_1_182 p) (ec7940_1890_1_173 p))

private theorem ec7940_1890_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p) ec7940_1890_1_18 (ec7940_1890_1_235 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_306 p ec7940_1890_1_18 (ec7940_1890_1_201 p) (ec7940_1890_1_235 p) (ec7940_1890_1_308 p)

private theorem ec7940_1890_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p) ec7940_1890_1_8 (ec7940_1890_1_145 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_306 p ec7940_1890_1_8 (ec7940_1890_1_115 p) (ec7940_1890_1_145 p) (ec7940_1890_1_349 p)

private theorem ec7940_1890_1_365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17423708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17423708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17423708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_156 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)

private theorem ec7940_1890_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17423708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17423708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17423708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)

private theorem ec7940_1890_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_156 (ec7940_1890_1_364 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)

private theorem ec7940_1890_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17423708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17423708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17423708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)

private theorem ec7940_1890_1_370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1890_1_369 p)

private theorem ec7940_1890_1_381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) ec7940_1890_1_105 ec7940_1890_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1890_1_105) (Nat.mul n ec7940_1890_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_377 p ec7940_1890_1_105 ec7940_1890_1_186

private theorem ec7940_1890_1_383 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1890_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_1890_1_30 ec7940_1890_1_122 (Nat.add ec7940_1890_1_83 ec7940_1890_1_102) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1890_1_62 (nat_lit 0) (ec7940_1890_1_39 ec7940_1890_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1890_1_153) (ec7940_1890_1_143 ec7940_1890_1_3 ec7940_1890_1_62 ec7940_1890_1_78 ec7940_1890_1_146) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1890_1_153 ec7940_1890_1_83 ec7940_1890_1_102 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1890_1_153 ec7940_1890_1_70 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1890_1_153 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1890_1_37 (nat_lit 0) ec7940_1890_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1890_1_153) (ec7940_1890_1_149 (nat_lit 1) ec7940_1890_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1890_1_270) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1890_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_1890_1_37) ec7940_1890_1_62 ec7940_1890_1_65 ec7940_1890_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1890_1_153 ec7940_1890_1_37 ec7940_1890_1_41 (nat_lit 1000000) (ec7940_1890_1_143 (nat_lit 1) ec7940_1890_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1890_1_270)) (ec7940_1890_1_149 ec7940_1890_1_3 ec7940_1890_1_62 ec7940_1890_1_78 ec7940_1890_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1890_1_62 ec7940_1890_1_37 Bool.false (nat_lit 1000000) (nat_lit 0) ec7940_1890_1_38)))

private theorem ec7940_1890_1_385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_35 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1890_1_62 (ec7940_1890_1_35 p) ec7940_1890_1_383 (ec7940_1890_1_88 p)

private theorem ec7940_1890_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_34 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_35 p) (ec7940_1890_1_34 p) (ec7940_1890_1_385 p) (ec7940_1890_1_80 p)

private theorem ec7940_1890_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_106 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)

private theorem ec7940_1890_1_389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_106 (ec7940_1890_1_386 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)

private theorem ec7940_1890_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_106 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)

private theorem ec7940_1890_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)

private theorem ec7940_1890_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1890_1_390 p)

private theorem ec7940_1890_1_394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1890_1_390 p)

private theorem ec7940_1890_1_395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1890_1_390 p)

private theorem ec7940_1890_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1890_1_390 p)

private theorem ec7940_1890_1_398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_36 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_117 p) (ec7940_1890_1_36 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_116 p) (ec7940_1890_1_117 p) ((ec7940_1890_1_60 p ec7940_1890_1_25 ((by decide +kernel))).2.1 (ec7940_1890_1_387 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1890_1_117 p) (ec7940_1890_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec7940_1890_1_6 p) ec7940_1890_1_25))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_1890_1_104 p) (ec7940_1890_1_7 p) (ec7940_1890_1_17 p).2.1)

private theorem ec7940_1890_1_399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_144 (ec7940_1890_1_361 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_144 (ec7940_1890_1_128 p) (ec7940_1890_1_361 p) (ec7940_1890_1_367 p)

private theorem ec7940_1890_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_36 p) (ec7940_1890_1_112 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1890_1_151 p).1 (ec7940_1890_1_398 p) ((ec7940_1890_1_93 p).1 (ec7940_1890_1_387 p))

private theorem ec7940_1890_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_99 (ec7940_1890_1_382 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_392 p ec7940_1890_1_99 (ec7940_1890_1_261 p) (ec7940_1890_1_382 p) (ec7940_1890_1_389 p)

private theorem ec7940_1890_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_138 (ec7940_1890_1_359 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_138 (ec7940_1890_1_54 p) (ec7940_1890_1_359 p) (ec7940_1890_1_399 p)

private theorem ec7940_1890_1_403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_95 (ec7940_1890_1_380 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_392 p ec7940_1890_1_95 (ec7940_1890_1_282 p) (ec7940_1890_1_380 p) (ec7940_1890_1_401 p)

private theorem ec7940_1890_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (ec7940_1890_1_53 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 ec7940_1890_1_133) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_368 p ec7940_1890_1_133 (ec7940_1890_1_53 p) (ec7940_1890_1_357 p) (ec7940_1890_1_402 p)

private theorem ec7940_1890_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_133 (ec7940_1890_1_357 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_133 (ec7940_1890_1_53 p) (ec7940_1890_1_357 p) (ec7940_1890_1_402 p)

private theorem ec7940_1890_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_130 (ec7940_1890_1_354 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_130 ec7940_1890_1_73 (ec7940_1890_1_354 p) (ec7940_1890_1_405 p)

private theorem ec7940_1890_1_407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_92 (ec7940_1890_1_363 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_392 p ec7940_1890_1_92 (ec7940_1890_1_166 p) (ec7940_1890_1_363 p) (ec7940_1890_1_403 p)

private theorem ec7940_1890_1_408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_120 (ec7940_1890_1_352 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_120 ec7940_1890_1_16 (ec7940_1890_1_352 p) (ec7940_1890_1_406 p)

private theorem ec7940_1890_1_409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_87 (ec7940_1890_1_360 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_392 p ec7940_1890_1_87 (ec7940_1890_1_181 p) (ec7940_1890_1_360 p) (ec7940_1890_1_407 p)

private theorem ec7940_1890_1_410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_107 (ec7940_1890_1_347 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_107 (ec7940_1890_1_257 p) (ec7940_1890_1_347 p) (ec7940_1890_1_408 p)

private theorem ec7940_1890_1_411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_100 (ec7940_1890_1_341 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_100 (ec7940_1890_1_239 p) (ec7940_1890_1_341 p) (ec7940_1890_1_410 p)

private theorem ec7940_1890_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_75 (ec7940_1890_1_355 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_392 p ec7940_1890_1_75 (ec7940_1890_1_277 p) (ec7940_1890_1_355 p) (ec7940_1890_1_409 p)

private theorem ec7940_1890_1_413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_94 (ec7940_1890_1_335 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_94 (ec7940_1890_1_209 p) (ec7940_1890_1_335 p) (ec7940_1890_1_411 p)

private theorem ec7940_1890_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_178 ec7940_1890_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_395 p (ec7940_1890_1_282 p) (ec7940_1890_1_264 p) ec7940_1890_1_178 ec7940_1890_1_192 (ec7940_1890_1_388 p ec7940_1890_1_95 (ec7940_1890_1_282 p) (ec7940_1890_1_380 p) (ec7940_1890_1_401 p)) (ec7940_1890_1_396 p (ec7940_1890_1_261 p) ec7940_1890_1_189 (nat_lit 2) (ec7940_1890_1_391 p ec7940_1890_1_99 (ec7940_1890_1_261 p) (ec7940_1890_1_382 p) (ec7940_1890_1_389 p))) (ec7940_1890_1_205 p (ec7940_1890_1_197 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1890_1_136 p)) (ec7940_1890_1_282 p) (ec7940_1890_1_264 p) (ec7940_1890_1_284 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec7940_1890_1_201 p) (nat_lit 2) (ec7940_1890_1_136 p) (ec7940_1890_1_261 p) (ec7940_1890_1_262 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_1890_1_197 p) (ec7940_1890_1_136 p) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_1890_1_59 (ec7940_1890_1_136 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1890_1_28))))

private theorem ec7940_1890_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 83199)) ec7940_1890_1_313) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_313 Bool.false (nat_lit 83199) (ec7940_1890_1_379 p (ec7940_1890_1_54 p) (ec7940_1890_1_53 p) ec7940_1890_1_244 ec7940_1890_1_240 (ec7940_1890_1_365 p ec7940_1890_1_138 (ec7940_1890_1_54 p) (ec7940_1890_1_359 p) (ec7940_1890_1_399 p)) (ec7940_1890_1_404 p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1890_1_35 p) (ec7940_1890_1_34 p) (ec7940_1890_1_80 p) (ec7940_1890_1_385 p)))

private theorem ec7940_1890_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) (ec7940_1890_1_282 p) ec7940_1890_1_180 → @Eq Real (ec7940_1890_1_277 p) (ec7940_1890_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_157 ec7940_1890_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_395 p (ec7940_1890_1_277 p) (ec7940_1890_1_282 p) ec7940_1890_1_157 ec7940_1890_1_180 (ec7940_1890_1_388 p ec7940_1890_1_75 (ec7940_1890_1_277 p) (ec7940_1890_1_355 p) (ec7940_1890_1_409 p))

private theorem ec7940_1890_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1890_1_280 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_106 ec7940_1890_1_63) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_388 p ec7940_1890_1_63 (ec7940_1890_1_280 p) (ec7940_1890_1_350 p) (ec7940_1890_1_412 p)

private theorem ec7940_1890_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (ec7940_1890_1_280 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_106 ec7940_1890_1_63) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_391 p ec7940_1890_1_63 (ec7940_1890_1_280 p) (ec7940_1890_1_350 p) (ec7940_1890_1_412 p)

private theorem ec7940_1890_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_63 (ec7940_1890_1_350 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_392 p ec7940_1890_1_63 (ec7940_1890_1_280 p) (ec7940_1890_1_350 p) (ec7940_1890_1_412 p)

private theorem ec7940_1890_1_420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_233 ec7940_1890_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_379 p ec7940_1890_1_73 (ec7940_1890_1_54 p) ec7940_1890_1_233 ec7940_1890_1_246 (ec7940_1890_1_365 p ec7940_1890_1_130 ec7940_1890_1_73 (ec7940_1890_1_354 p) (ec7940_1890_1_405 p)) (ec7940_1890_1_368 p ec7940_1890_1_138 (ec7940_1890_1_54 p) (ec7940_1890_1_359 p) (ec7940_1890_1_399 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec7940_1890_1_62 (ec7940_1890_1_35 p) (ec7940_1890_1_88 p) ec7940_1890_1_383)

private theorem ec7940_1890_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (ec7940_1890_1_128 p) ec7940_1890_1_248 → @LE.le Real Real.instLE (ec7940_1890_1_209 p) (ec7940_1890_1_128 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_212 ec7940_1890_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_379 p (ec7940_1890_1_209 p) (ec7940_1890_1_128 p) ec7940_1890_1_212 ec7940_1890_1_248 (ec7940_1890_1_365 p ec7940_1890_1_94 (ec7940_1890_1_209 p) (ec7940_1890_1_335 p) (ec7940_1890_1_411 p))

private theorem ec7940_1890_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_91 (ec7940_1890_1_332 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_91 ec7940_1890_1_15 (ec7940_1890_1_332 p) (ec7940_1890_1_413 p)

private theorem ec7940_1890_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1890_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_156 ec7940_1890_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_365 p ec7940_1890_1_91 ec7940_1890_1_15 (ec7940_1890_1_332 p) (ec7940_1890_1_413 p)

private theorem ec7940_1890_1_424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) ec7940_1890_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 ec7940_1890_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_368 p ec7940_1890_1_91 ec7940_1890_1_15 (ec7940_1890_1_332 p) (ec7940_1890_1_413 p)

private theorem ec7940_1890_1_425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 83199)) ec7940_1890_1_311) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_311 Bool.false (nat_lit 83199) (ec7940_1890_1_420 p)

private theorem ec7940_1890_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1890_1_15) (Nat.mul (nat_lit 256) ec7940_1890_1_210) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_377 p ec7940_1890_1_15 ec7940_1890_1_210 (nat_lit 256) (ec7940_1890_1_424 p)

private theorem ec7940_1890_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1890_1_15)) (Nat.mul (nat_lit 6) ec7940_1890_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_373 p ec7940_1890_1_15 ec7940_1890_1_211 (nat_lit 6) (ec7940_1890_1_423 p)

private theorem ec7940_1890_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_85 (ec7940_1890_1_324 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_85 ec7940_1890_1_14 (ec7940_1890_1_324 p) (ec7940_1890_1_422 p)

private theorem ec7940_1890_1_429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) ec7940_1890_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 ec7940_1890_1_85) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_368 p ec7940_1890_1_85 ec7940_1890_1_14 (ec7940_1890_1_324 p) (ec7940_1890_1_422 p)

private theorem ec7940_1890_1_430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1890_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_156 ec7940_1890_1_85) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_365 p ec7940_1890_1_85 ec7940_1890_1_14 (ec7940_1890_1_324 p) (ec7940_1890_1_422 p)

private theorem ec7940_1890_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) (ec7940_1890_1_277 p) ec7940_1890_1_159 → @Eq Real (ec7940_1890_1_280 p) (ec7940_1890_1_277 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_155 ec7940_1890_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_395 p (ec7940_1890_1_280 p) (ec7940_1890_1_277 p) ec7940_1890_1_155 ec7940_1890_1_159 (ec7940_1890_1_417 p)

private theorem ec7940_1890_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_42 (ec7940_1890_1_345 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_392 p ec7940_1890_1_42 (ec7940_1890_1_255 p) (ec7940_1890_1_345 p) (ec7940_1890_1_419 p)

private theorem ec7940_1890_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1890_1_255 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_106 ec7940_1890_1_42) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_388 p ec7940_1890_1_42 (ec7940_1890_1_255 p) (ec7940_1890_1_345 p) (ec7940_1890_1_419 p)

private theorem ec7940_1890_1_434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (ec7940_1890_1_255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_106 ec7940_1890_1_42) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_391 p ec7940_1890_1_42 (ec7940_1890_1_255 p) (ec7940_1890_1_345 p) (ec7940_1890_1_419 p)

private theorem ec7940_1890_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) ec7940_1890_1_14 ec7940_1890_1_206 → @Eq Real ec7940_1890_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1890_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_215 ec7940_1890_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_375 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1890_1_15) ec7940_1890_1_14 ec7940_1890_1_215 ec7940_1890_1_206 (ec7940_1890_1_427 p)

private theorem ec7940_1890_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) ec7940_1890_1_315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_314 ec7940_1890_1_315) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_378 p ec7940_1890_1_314 ec7940_1890_1_315 Bool.false Bool.false (ec7940_1890_1_425 p)

private theorem ec7940_1890_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_74 (ec7940_1890_1_319 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_74 ec7940_1890_1_13 (ec7940_1890_1_319 p) (ec7940_1890_1_428 p)

private theorem ec7940_1890_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1890_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_156 ec7940_1890_1_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_365 p ec7940_1890_1_74 ec7940_1890_1_13 (ec7940_1890_1_319 p) (ec7940_1890_1_428 p)

private theorem ec7940_1890_1_439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) ec7940_1890_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 ec7940_1890_1_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_368 p ec7940_1890_1_74 ec7940_1890_1_13 (ec7940_1890_1_319 p) (ec7940_1890_1_428 p)

private theorem ec7940_1890_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1890_1_209 p) (ec7940_1890_1_128 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_212 ec7940_1890_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_421 p (ec7940_1890_1_368 p ec7940_1890_1_144 (ec7940_1890_1_128 p) (ec7940_1890_1_361 p) (ec7940_1890_1_367 p))

private theorem ec7940_1890_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1890_1_255 p)) (Nat.mul (nat_lit 4) ec7940_1890_1_137) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_396 p (ec7940_1890_1_255 p) ec7940_1890_1_137 (nat_lit 4) (ec7940_1890_1_434 p)

private theorem ec7940_1890_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1890_1_255 p))) (Nat.mul (nat_lit 8) ec7940_1890_1_139) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1890_1_390 p) (ec7940_1890_1_255 p) ec7940_1890_1_139 (nat_lit 8) (ec7940_1890_1_433 p)

private theorem ec7940_1890_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1890_1_273 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_106 ec7940_1890_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_388 p ec7940_1890_1_26 (ec7940_1890_1_273 p) (ec7940_1890_1_333 p) (ec7940_1890_1_432 p)

private theorem ec7940_1890_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_26 (ec7940_1890_1_333 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_392 p ec7940_1890_1_26 (ec7940_1890_1_273 p) (ec7940_1890_1_333 p) (ec7940_1890_1_432 p)

private theorem ec7940_1890_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (ec7940_1890_1_273 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_106 ec7940_1890_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_391 p ec7940_1890_1_26 (ec7940_1890_1_273 p) (ec7940_1890_1_333 p) (ec7940_1890_1_432 p)

private theorem ec7940_1890_1_446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) ec7940_1890_1_73 ec7940_1890_1_236 → @Eq Real ec7940_1890_1_73 ec7940_1890_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_202 ec7940_1890_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_375 p ec7940_1890_1_13 ec7940_1890_1_73 ec7940_1890_1_202 ec7940_1890_1_236 (ec7940_1890_1_438 p)

private theorem ec7940_1890_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1890_1_124 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_156 ec7940_1890_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_365 p ec7940_1890_1_67 (ec7940_1890_1_124 p) (ec7940_1890_1_289 p) (ec7940_1890_1_437 p)

private theorem ec7940_1890_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_67 (ec7940_1890_1_289 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_67 (ec7940_1890_1_124 p) (ec7940_1890_1_289 p) (ec7940_1890_1_437 p)

private theorem ec7940_1890_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (ec7940_1890_1_124 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 ec7940_1890_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_368 p ec7940_1890_1_67 (ec7940_1890_1_124 p) (ec7940_1890_1_289 p) (ec7940_1890_1_437 p)

private theorem ec7940_1890_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_52 (ec7940_1890_1_253 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_52 ec7940_1890_1_105 (ec7940_1890_1_253 p) (ec7940_1890_1_448 p)

private theorem ec7940_1890_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) ec7940_1890_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 ec7940_1890_1_52) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_368 p ec7940_1890_1_52 ec7940_1890_1_105 (ec7940_1890_1_253 p) (ec7940_1890_1_448 p)

private theorem ec7940_1890_1_452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1890_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_156 ec7940_1890_1_52) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_365 p ec7940_1890_1_52 ec7940_1890_1_105 (ec7940_1890_1_253 p) (ec7940_1890_1_448 p)

private theorem ec7940_1890_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1890_1_265 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_106 ec7940_1890_1_11) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_388 p ec7940_1890_1_11 (ec7940_1890_1_265 p) (ec7940_1890_1_286 p) (ec7940_1890_1_444 p)

private theorem ec7940_1890_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (ec7940_1890_1_265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_106 ec7940_1890_1_11) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_391 p ec7940_1890_1_11 (ec7940_1890_1_265 p) (ec7940_1890_1_286 p) (ec7940_1890_1_444 p)

private theorem ec7940_1890_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) ec7940_1890_1_11 (ec7940_1890_1_286 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_392 p ec7940_1890_1_11 (ec7940_1890_1_265 p) (ec7940_1890_1_286 p) (ec7940_1890_1_444 p)

private theorem ec7940_1890_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) (ec7940_1890_1_259 p) ec7940_1890_1_147 → @Eq Real (ec7940_1890_1_273 p) (ec7940_1890_1_259 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_134 ec7940_1890_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_395 p (ec7940_1890_1_273 p) (ec7940_1890_1_259 p) ec7940_1890_1_134 ec7940_1890_1_147 (ec7940_1890_1_443 p)

private theorem ec7940_1890_1_457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1890_1_105)) (Nat.mul (nat_lit 594) ec7940_1890_1_188) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_373 p ec7940_1890_1_105 ec7940_1890_1_188 (nat_lit 594) (ec7940_1890_1_452 p)

private theorem ec7940_1890_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec7940_1890_1_105) (Nat.mul (nat_lit 3) ec7940_1890_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_381 p (nat_lit 3) (ec7940_1890_1_451 p)

private theorem ec7940_1890_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1890_1_105) (Nat.mul (nat_lit 100) ec7940_1890_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_381 p (nat_lit 100) (ec7940_1890_1_451 p)

private theorem ec7940_1890_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (ec7940_1890_1_57 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 ec7940_1890_1_27) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_368 p ec7940_1890_1_27 (ec7940_1890_1_57 p) (ec7940_1890_1_222 p) (ec7940_1890_1_450 p)

private theorem ec7940_1890_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1890_1_57 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_156 ec7940_1890_1_27) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_365 p ec7940_1890_1_27 (ec7940_1890_1_57 p) (ec7940_1890_1_222 p) (ec7940_1890_1_450 p)

private theorem ec7940_1890_1_462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_27 (ec7940_1890_1_222 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_27 (ec7940_1890_1_57 p) (ec7940_1890_1_222 p) (ec7940_1890_1_450 p)

private theorem ec7940_1890_1_463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_181 p) (ec7940_1890_1_166 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_168 ec7940_1890_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1890_1_390 p) (ec7940_1890_1_166 p) (ec7940_1890_1_181 p) ec7940_1890_1_168 ec7940_1890_1_163 (ec7940_1890_1_388 p ec7940_1890_1_92 (ec7940_1890_1_166 p) (ec7940_1890_1_363 p) (ec7940_1890_1_403 p)) (ec7940_1890_1_391 p ec7940_1890_1_87 (ec7940_1890_1_181 p) (ec7940_1890_1_360 p) (ec7940_1890_1_407 p))

private theorem ec7940_1890_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_277 p) (ec7940_1890_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_157 ec7940_1890_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_416 p (ec7940_1890_1_391 p ec7940_1890_1_95 (ec7940_1890_1_282 p) (ec7940_1890_1_380 p) (ec7940_1890_1_401 p))

private theorem ec7940_1890_1_465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) ec7940_1890_1_16 ec7940_1890_1_228 → @Eq Real ec7940_1890_1_16 ec7940_1890_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_188 ec7940_1890_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_375 p ec7940_1890_1_105 ec7940_1890_1_16 ec7940_1890_1_188 ec7940_1890_1_228 (ec7940_1890_1_452 p)

private theorem ec7940_1890_1_466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_168 ec7940_1890_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_463 p (ec7940_1890_1_175 p)

private theorem ec7940_1890_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1890_1_279 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_106 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_388 p (nat_lit 1) (ec7940_1890_1_279 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) (ec7940_1890_1_455 p)

private theorem ec7940_1890_1_468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (ec7940_1890_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_106 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_391 p (nat_lit 1) (ec7940_1890_1_279 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) (ec7940_1890_1_455 p)

private theorem ec7940_1890_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_53 p) (ec7940_1890_1_209 p)) (Nat.add ec7940_1890_1_240 ec7940_1890_1_214) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_371 p (ec7940_1890_1_53 p) (ec7940_1890_1_209 p) ec7940_1890_1_240 ec7940_1890_1_214 (ec7940_1890_1_404 p) (ec7940_1890_1_368 p ec7940_1890_1_94 (ec7940_1890_1_209 p) (ec7940_1890_1_335 p) (ec7940_1890_1_411 p))

private theorem ec7940_1890_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) (ec7940_1890_1_273 p) ec7940_1890_1_135 → @Eq Real (ec7940_1890_1_265 p) (ec7940_1890_1_273 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_125 ec7940_1890_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_395 p (ec7940_1890_1_265 p) (ec7940_1890_1_273 p) ec7940_1890_1_125 ec7940_1890_1_135 (ec7940_1890_1_453 p)

private theorem ec7940_1890_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) ec7940_1890_1_2 ec7940_1890_1_77 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_366 p ec7940_1890_1_2 (ec7940_1890_1_176 p) ec7940_1890_1_77 (ec7940_1890_1_462 p)

private theorem ec7940_1890_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (ec7940_1890_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 ec7940_1890_1_2) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_368 p ec7940_1890_1_2 (ec7940_1890_1_176 p) ec7940_1890_1_77 (ec7940_1890_1_462 p)

private theorem ec7940_1890_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1890_1_176 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_156 ec7940_1890_1_2) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_365 p ec7940_1890_1_2 (ec7940_1890_1_176 p) ec7940_1890_1_77 (ec7940_1890_1_462 p)

private theorem ec7940_1890_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1890_1_124 p)) ec7940_1890_1_190 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_57 p) (ec7940_1890_1_124 p))) (Nat.add ec7940_1890_1_177 ec7940_1890_1_190) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_370 p (ec7940_1890_1_57 p) (ec7940_1890_1_124 p) ec7940_1890_1_177 ec7940_1890_1_190 (ec7940_1890_1_461 p)

private theorem ec7940_1890_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1890_1_15) ec7940_1890_1_213 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1890_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1890_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_198 ec7940_1890_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_379 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1890_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1890_1_15) ec7940_1890_1_198 ec7940_1890_1_213 (ec7940_1890_1_457 p)

private theorem ec7940_1890_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1890_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1890_1_156 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_365 p (nat_lit 1) ec7940_1890_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17423708)) (ec7940_1890_1_471 p)

private theorem ec7940_1890_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p)) ec7940_1890_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1890_1_156 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_368 p (nat_lit 1) ec7940_1890_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17423708)) (ec7940_1890_1_471 p)

private theorem ec7940_1890_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_390 p) (ec7940_1890_1_280 p) ec7940_1890_1_141 → @Eq Real (ec7940_1890_1_279 p) (ec7940_1890_1_280 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_118 ec7940_1890_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_395 p (ec7940_1890_1_279 p) (ec7940_1890_1_280 p) ec7940_1890_1_118 ec7940_1890_1_141 (ec7940_1890_1_467 p)

private theorem ec7940_1890_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_257 p) ec7940_1890_1_113) ec7940_1890_1_288 → @LT.lt Real Real.instLT (ec7940_1890_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_257 p) ec7940_1890_1_113) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_169 ec7940_1890_1_288) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_376 p (ec7940_1890_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_257 p) ec7940_1890_1_113) ec7940_1890_1_169 ec7940_1890_1_288 (ec7940_1890_1_473 p)

private theorem ec7940_1890_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_157 ec7940_1890_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_464 p (ec7940_1890_1_205 p (ec7940_1890_1_183 p) (ec7940_1890_1_197 p) (ec7940_1890_1_277 p) (ec7940_1890_1_282 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_1890_1_216 p (ec7940_1890_1_183 p)) (ec7940_1890_1_277 p) (ec7940_1890_1_293 p) (ec7940_1890_1_204 p (ec7940_1890_1_183 p) (ec7940_1890_1_229 p) (ec7940_1890_1_219 p) (ec7940_1890_1_293 p) (ec7940_1890_1_203 p) (ec7940_1890_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec7940_1890_1_183 p) (ec7940_1890_1_229 p) ec7940_1890_1_37 (ec7940_1890_1_229 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec7940_1890_1_229 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1890_1_183 p) (ec7940_1890_1_201 p) (ec7940_1890_1_219 p) (ec7940_1890_1_229 p) (ec7940_1890_1_293 p) (ec7940_1890_1_187 p) (ec7940_1890_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_1890_1_183 p) ec7940_1890_1_37 (ec7940_1890_1_229 p) (ec7940_1890_1_229 p) (ec7940_1890_1_234 p)))) (ec7940_1890_1_284 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_1890_1_28 (ec7940_1890_1_127 p)))

private theorem ec7940_1890_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1890_1_37)) (Nat.mul (nat_lit 69) ec7940_1890_1_164) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_373 p ec7940_1890_1_37 ec7940_1890_1_164 (nat_lit 69) (ec7940_1890_1_476 p)

private theorem ec7940_1890_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1890_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add (nat_lit 0) ec7940_1890_1_162) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_376 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1890_1_37 (nat_lit 0) ec7940_1890_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1890_1_369 p)) (ec7940_1890_1_477 p)

private theorem ec7940_1890_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add (nat_lit 0) ec7940_1890_1_162) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_482 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_1890_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1890_1_105) ec7940_1890_1_193 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1890_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1890_1_105) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_167 ec7940_1890_1_193) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_376 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1890_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1890_1_105) ec7940_1890_1_167 ec7940_1890_1_193 (ec7940_1890_1_481 p)

private theorem ec7940_1890_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) ec7940_1890_1_266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_260 ec7940_1890_1_266) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_394 p ec7940_1890_1_260 ec7940_1890_1_266 Bool.false Bool.false (ec7940_1890_1_480 p)

private theorem ec7940_1890_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_261 p) (ec7940_1890_1_265 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_185 ec7940_1890_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_395 p (ec7940_1890_1_261 p) (ec7940_1890_1_265 p) ec7940_1890_1_185 ec7940_1890_1_126 (ec7940_1890_1_388 p ec7940_1890_1_99 (ec7940_1890_1_261 p) (ec7940_1890_1_382 p) (ec7940_1890_1_389 p)) (ec7940_1890_1_454 p)

private theorem ec7940_1890_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 1130426)) ec7940_1890_1_170) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_170 Bool.true (nat_lit 1130426) (ec7940_1890_1_483 p)

private theorem ec7940_1890_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_185 ec7940_1890_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_486 p (ec7940_1890_1_205 p (ec7940_1890_1_136 p) (ec7940_1890_1_142 p) (ec7940_1890_1_261 p) (ec7940_1890_1_265 p) (ec7940_1890_1_262 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1890_1_265 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec7940_1890_1_90 p) (ec7940_1890_1_6 p)))

private theorem ec7940_1890_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1890_1_73 ec7940_1890_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_202 ec7940_1890_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_446 p (ec7940_1890_1_368 p ec7940_1890_1_130 ec7940_1890_1_73 (ec7940_1890_1_354 p) (ec7940_1890_1_405 p))

private theorem ec7940_1890_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_202 ec7940_1890_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_489 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec7940_1890_1_62 Bool.false (nat_lit 1000000) (nat_lit 1) ec7940_1890_1_38)

private theorem ec7940_1890_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_124 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30) (ec7940_1890_1_53 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_245 ec7940_1890_1_194) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_375 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30) (ec7940_1890_1_53 p)) (ec7940_1890_1_124 p) ec7940_1890_1_245 ec7940_1890_1_194 (ec7940_1890_1_373 p (ec7940_1890_1_53 p) ec7940_1890_1_241 (nat_lit 30) (ec7940_1890_1_365 p ec7940_1890_1_133 (ec7940_1890_1_53 p) (ec7940_1890_1_357 p) (ec7940_1890_1_402 p))) (ec7940_1890_1_449 p)

private theorem ec7940_1890_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_245 ec7940_1890_1_194) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_491 p (ec7940_1890_1_93 p).2.1

private theorem ec7940_1890_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.mul (Nat.succ (nat_lit 1)) ec7940_1890_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_393 p ec7940_1890_1_252 Bool.false (nat_lit 1) (ec7940_1890_1_488 p)

private theorem ec7940_1890_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 83199)) ec7940_1890_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_294 Bool.false (nat_lit 83199) (ec7940_1890_1_490 p)

private theorem ec7940_1890_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1890_1_33 ec7940_1890_1_14)) (Nat.add ec7940_1890_1_238 ec7940_1890_1_207) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_370 p ec7940_1890_1_33 ec7940_1890_1_14 ec7940_1890_1_238 ec7940_1890_1_207 (ec7940_1890_1_373 p ec7940_1890_1_16 ec7940_1890_1_227 (nat_lit 6) (ec7940_1890_1_365 p ec7940_1890_1_120 ec7940_1890_1_16 (ec7940_1890_1_352 p) (ec7940_1890_1_406 p))) (ec7940_1890_1_430 p)

private theorem ec7940_1890_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_1890_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_296 Bool.false (nat_lit 6399) (ec7940_1890_1_492 p)

private theorem ec7940_1890_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) ec7940_1890_1_302 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_254 ec7940_1890_1_302) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_394 p ec7940_1890_1_254 ec7940_1890_1_302 Bool.false Bool.false (ec7940_1890_1_493 p)

private theorem ec7940_1890_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) ec7940_1890_1_327 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_297 ec7940_1890_1_327) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_378 p ec7940_1890_1_297 ec7940_1890_1_327 Bool.false Bool.false (ec7940_1890_1_494 p)

private theorem ec7940_1890_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 80) ec7940_1890_1_106 (Nat.add (Nat.add ec7940_1890_1_340 ec7940_1890_1_348) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec7940_1890_1_139) (ec7940_1890_1_110 ec7940_1890_1_92))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (Nat.add ec7940_1890_1_340 ec7940_1890_1_348) Bool.true → @LT.lt Real Real.instLT (ec7940_1890_1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1890_1_255 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p) (Nat.add ec7940_1890_1_340 ec7940_1890_1_348) (ec7940_1890_1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1890_1_255 p)) (ec7940_1890_1_110 ec7940_1890_1_92) (Nat.mul (nat_lit 8) ec7940_1890_1_139) (ec7940_1890_1_391 p ec7940_1890_1_92 (ec7940_1890_1_166 p) (ec7940_1890_1_363 p) (ec7940_1890_1_403 p)) (ec7940_1890_1_442 p)

private theorem ec7940_1890_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 80) ec7940_1890_1_106 (Nat.add (Nat.add ec7940_1890_1_340 ec7940_1890_1_348) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 8) ec7940_1890_1_139) (ec7940_1890_1_110 ec7940_1890_1_92))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (Nat.add ec7940_1890_1_340 ec7940_1890_1_348) Bool.true → @LT.lt Real Real.instLT (ec7940_1890_1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1890_1_255 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_499 p (nat_lit 0)

private theorem ec7940_1890_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec7940_1890_1_106 (ec7940_1890_1_386 p)) (Nat.add ec7940_1890_1_340 ec7940_1890_1_348) Bool.true → @LT.lt Real Real.instLT (ec7940_1890_1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1890_1_255 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_500 p ((by decide +kernel))

private theorem ec7940_1890_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) ec7940_1890_1_13 ec7940_1890_1_200 → @Eq Real ec7940_1890_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1890_1_33 ec7940_1890_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_295 ec7940_1890_1_200) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_375 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1890_1_33 ec7940_1890_1_14) ec7940_1890_1_13 ec7940_1890_1_295 ec7940_1890_1_200 (ec7940_1890_1_495 p)

private theorem ec7940_1890_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_280 p) (ec7940_1890_1_277 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_155 ec7940_1890_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_431 p (ec7940_1890_1_391 p ec7940_1890_1_75 (ec7940_1890_1_277 p) (ec7940_1890_1_355 p) (ec7940_1890_1_409 p))

private theorem ec7940_1890_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_155 ec7940_1890_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_503 p (ec7940_1890_1_269 p)

private theorem ec7940_1890_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) ec7940_1890_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_298 ec7940_1890_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_378 p ec7940_1890_1_298 ec7940_1890_1_291 Bool.false Bool.false (ec7940_1890_1_496 p)

private theorem ec7940_1890_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1890_1_16 ec7940_1890_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_188 ec7940_1890_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_465 p (ec7940_1890_1_368 p ec7940_1890_1_120 ec7940_1890_1_16 (ec7940_1890_1_352 p) (ec7940_1890_1_406 p))

private theorem ec7940_1890_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_188 ec7940_1890_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_506 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec7940_1890_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 499199)) ec7940_1890_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_287 Bool.false (nat_lit 499199) (ec7940_1890_1_507 p)

private theorem ec7940_1890_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_314 ec7940_1890_1_315) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_436 p (ec7940_1890_1_415 p)

private theorem ec7940_1890_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_257 p) ec7940_1890_1_113) (Nat.add ec7940_1890_1_224 ec7940_1890_1_191) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_371 p (ec7940_1890_1_257 p) ec7940_1890_1_113 ec7940_1890_1_224 ec7940_1890_1_191 (ec7940_1890_1_368 p ec7940_1890_1_107 (ec7940_1890_1_257 p) (ec7940_1890_1_347 p) (ec7940_1890_1_408 p)) (ec7940_1890_1_458 p)

private theorem ec7940_1890_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1890_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1890_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_215 ec7940_1890_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_435 p (ec7940_1890_1_429 p)

private theorem ec7940_1890_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_215 ec7940_1890_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_511 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec7940_1890_1_513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1890_1_181 p) (ec7940_1890_1_279 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_165 ec7940_1890_1_114) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1890_1_390 p) (ec7940_1890_1_181 p) (ec7940_1890_1_279 p) ec7940_1890_1_165 ec7940_1890_1_114 (ec7940_1890_1_388 p ec7940_1890_1_87 (ec7940_1890_1_181 p) (ec7940_1890_1_360 p) (ec7940_1890_1_407 p)) (ec7940_1890_1_468 p)

private theorem ec7940_1890_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_239 p) (ec7940_1890_1_57 p)) (Nat.add ec7940_1890_1_221 ec7940_1890_1_179) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_371 p (ec7940_1890_1_239 p) (ec7940_1890_1_57 p) ec7940_1890_1_221 ec7940_1890_1_179 (ec7940_1890_1_368 p ec7940_1890_1_100 (ec7940_1890_1_239 p) (ec7940_1890_1_341 p) (ec7940_1890_1_410 p)) (ec7940_1890_1_460 p)

private theorem ec7940_1890_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 83199)) ec7940_1890_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_290 Bool.false (nat_lit 83199) (ec7940_1890_1_512 p)

private theorem ec7940_1890_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_239 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_53 p) (ec7940_1890_1_209 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_218 ec7940_1890_1_300) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_374 p (ec7940_1890_1_239 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_53 p) (ec7940_1890_1_209 p)) ec7940_1890_1_218 ec7940_1890_1_300 (ec7940_1890_1_365 p ec7940_1890_1_100 (ec7940_1890_1_239 p) (ec7940_1890_1_341 p) (ec7940_1890_1_410 p)) (ec7940_1890_1_469 p)

private theorem ec7940_1890_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) ec7940_1890_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_292 ec7940_1890_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_378 p ec7940_1890_1_292 ec7940_1890_1_285 Bool.false Bool.false (ec7940_1890_1_515 p)

private theorem ec7940_1890_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_279 p) (ec7940_1890_1_280 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_118 ec7940_1890_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_478 p (ec7940_1890_1_418 p)

private theorem ec7940_1890_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_273 p) (ec7940_1890_1_259 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_134 ec7940_1890_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_456 p (ec7940_1890_1_441 p)

private theorem ec7940_1890_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1890_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1890_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_198 ec7940_1890_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_475 p (ec7940_1890_1_426 p)

private theorem ec7940_1890_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_198 ec7940_1890_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_520 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_1890_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_118 ec7940_1890_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_518 p (ec7940_1890_1_342 p)

private theorem ec7940_1890_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_134 ec7940_1890_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_519 p (ec7940_1890_1_232 p (ec7940_1890_1_108 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1890_1_36 p)) (ec7940_1890_1_273 p) (ec7940_1890_1_259 p) (ec7940_1890_1_274 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec7940_1890_1_230 p) (nat_lit 4) (ec7940_1890_1_36 p) (ec7940_1890_1_255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1890_1_255 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_1890_1_108 p) (ec7940_1890_1_36 p) Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_1890_1_58 (ec7940_1890_1_36 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1890_1_21))))

private theorem ec7940_1890_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 1949)) ec7940_1890_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_281 Bool.false (nat_lit 1949) (ec7940_1890_1_521 p)

private theorem ec7940_1890_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_260 ec7940_1890_1_266) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_485 p (ec7940_1890_1_414 p)

private theorem ec7940_1890_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) ec7940_1890_1_250 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_225 ec7940_1890_1_250) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_394 p ec7940_1890_1_225 ec7940_1890_1_250 Bool.false Bool.false (ec7940_1890_1_522 p)

private theorem ec7940_1890_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_265 p) (ec7940_1890_1_273 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_125 ec7940_1890_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_470 p (ec7940_1890_1_445 p)

private theorem ec7940_1890_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.mul (Nat.succ (nat_lit 1)) ec7940_1890_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_393 p ec7940_1890_1_231 Bool.false (nat_lit 1) (ec7940_1890_1_523 p)

private theorem ec7940_1890_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_57 p) (ec7940_1890_1_124 p))) (Nat.add ec7940_1890_1_177 ec7940_1890_1_190) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_474 p (ec7940_1890_1_447 p)

private theorem ec7940_1890_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) ec7940_1890_1_334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_328 ec7940_1890_1_334) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_394 p ec7940_1890_1_328 ec7940_1890_1_334 Bool.false Bool.false (ec7940_1890_1_525 p)

private theorem ec7940_1890_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1890_1_369 p) (ec7940_1890_1_176 p) ec7940_1890_1_174 → @Eq Real (ec7940_1890_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_57 p) (ec7940_1890_1_124 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_268 ec7940_1890_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_375 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_57 p) (ec7940_1890_1_124 p)) (ec7940_1890_1_176 p) ec7940_1890_1_268 ec7940_1890_1_174 (ec7940_1890_1_529 p)

private theorem ec7940_1890_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_125 ec7940_1890_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_527 p (ec7940_1890_1_232 p (ec7940_1890_1_96 p) (ec7940_1890_1_108 p) (ec7940_1890_1_265 p) (ec7940_1890_1_273 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_1890_1_247 p (ec7940_1890_1_96 p)) (ec7940_1890_1_265 p) (ec7940_1890_1_283 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1890_1_230 p) (ec7940_1890_1_96 p) (ec7940_1890_1_256 p) (ec7940_1890_1_148 p) (ec7940_1890_1_283 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1890_1_34 p) (ec7940_1890_1_201 p) (ec7940_1890_1_103 p) (ec7940_1890_1_229 p) (ec7940_1890_1_256 p) (ec7940_1890_1_48 p) (ec7940_1890_1_203 p) (ec7940_1890_1_43 p ec7940_1890_1_37 (ec7940_1890_1_229 p) (ec7940_1890_1_229 p) (ec7940_1890_1_234 p))) (ec7940_1890_1_101 p) (ec7940_1890_1_43 p (ec7940_1890_1_229 p) (ec7940_1890_1_148 p) (ec7940_1890_1_267 p) (ec7940_1890_1_322 p))) (ec7940_1890_1_204 p (ec7940_1890_1_142 p) (ec7940_1890_1_229 p) (ec7940_1890_1_199 p) (ec7940_1890_1_283 p) (ec7940_1890_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1890_1_96 p) (ec7940_1890_1_34 p) (ec7940_1890_1_148 p) (ec7940_1890_1_103 p) (ec7940_1890_1_199 p) (ec7940_1890_1_101 p) (ec7940_1890_1_48 p) (ec7940_1890_1_47 p (ec7940_1890_1_148 p) ec7940_1890_1_37 (ec7940_1890_1_148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec7940_1890_1_148 p)))) (ec7940_1890_1_47 p (ec7940_1890_1_229 p) (ec7940_1890_1_148 p) (ec7940_1890_1_267 p) (ec7940_1890_1_322 p)))) (ec7940_1890_1_274 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_1890_1_21 (ec7940_1890_1_7 p)))

private theorem ec7940_1890_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.mul (Nat.succ (nat_lit 1)) ec7940_1890_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_393 p ec7940_1890_1_220 Bool.false (nat_lit 1) (ec7940_1890_1_532 p)

private theorem ec7940_1890_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1890_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1890_1_105) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_167 ec7940_1890_1_193) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_484 p (ec7940_1890_1_459 p)

private theorem ec7940_1890_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_167 ec7940_1890_1_193) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_534 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec7940_1890_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) ec7940_1890_1_242 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_226 ec7940_1890_1_242) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_394 p ec7940_1890_1_226 ec7940_1890_1_242 Bool.false Bool.false (ec7940_1890_1_533 p)

private theorem ec7940_1890_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 16382)) ec7940_1890_1_263) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_263 Bool.true (nat_lit 16382) (ec7940_1890_1_535 p)

private theorem ec7940_1890_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1890_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1890_1_33 ec7940_1890_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_295 ec7940_1890_1_200) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_502 p (ec7940_1890_1_439 p)

private theorem ec7940_1890_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_295 ec7940_1890_1_200) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_538 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec7940_1890_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_257 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_239 p) (ec7940_1890_1_57 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_223 ec7940_1890_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_374 p (ec7940_1890_1_257 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_239 p) (ec7940_1890_1_57 p)) ec7940_1890_1_223 ec7940_1890_1_278 (ec7940_1890_1_365 p ec7940_1890_1_107 (ec7940_1890_1_257 p) (ec7940_1890_1_347 p) (ec7940_1890_1_408 p)) (ec7940_1890_1_514 p)

private theorem ec7940_1890_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 83199)) ec7940_1890_1_326) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_326 Bool.false (nat_lit 83199) (ec7940_1890_1_539 p)

private theorem ec7940_1890_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) ec7940_1890_1_317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_271 ec7940_1890_1_317) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_378 p ec7940_1890_1_271 ec7940_1890_1_317 Bool.true Bool.false (ec7940_1890_1_537 p)

private theorem ec7940_1890_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1890_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_257 p) ec7940_1890_1_113) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_169 ec7940_1890_1_288) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_479 p (ec7940_1890_1_510 p)

private theorem ec7940_1890_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_271 ec7940_1890_1_317) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_542 p (ec7940_1890_1_372 p ec7940_1890_1_316 Bool.false (nat_lit 6399) (ec7940_1890_1_374 p (ec7940_1890_1_128 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec7940_1890_1_53 p)) ec7940_1890_1_249 ec7940_1890_1_243 (ec7940_1890_1_365 p ec7940_1890_1_144 (ec7940_1890_1_128 p) (ec7940_1890_1_361 p) (ec7940_1890_1_367 p)) (ec7940_1890_1_377 p (ec7940_1890_1_53 p) ec7940_1890_1_240 (nat_lit 16) (ec7940_1890_1_404 p)) (ec7940_1890_1_60 p ec7940_1890_1_22 ((by decide +kernel))).2.2.1))

private theorem ec7940_1890_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_298 ec7940_1890_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_505 p (ec7940_1890_1_508 p)

private theorem ec7940_1890_1_546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) ec7940_1890_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_337 ec7940_1890_1_343) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_378 p ec7940_1890_1_337 ec7940_1890_1_343 Bool.false Bool.false (ec7940_1890_1_545 p)

private theorem ec7940_1890_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1890_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1890_1_57 p) (ec7940_1890_1_124 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_268 ec7940_1890_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_531 p (ec7940_1890_1_472 p)

private theorem ec7940_1890_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_268 ec7940_1890_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_547 p ((ec7940_1890_1_158 p).2.2.2.2.2.2.1 (ec7940_1890_1_400 p))

private theorem ec7940_1890_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec7940_1890_1_310) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_372 p ec7940_1890_1_310 Bool.false (nat_lit 6399) (ec7940_1890_1_548 p)

private theorem ec7940_1890_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) ec7940_1890_1_325 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_312 ec7940_1890_1_325) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_378 p ec7940_1890_1_312 ec7940_1890_1_325 Bool.false Bool.false (ec7940_1890_1_549 p)

private theorem ec7940_1890_1_551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_225 ec7940_1890_1_250) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_526 p (ec7940_1890_1_504 p)

private theorem ec7940_1890_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_292 ec7940_1890_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_517 p (ec7940_1890_1_524 p)

private theorem ec7940_1890_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) ec7940_1890_1_339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_336 ec7940_1890_1_339) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_378 p ec7940_1890_1_336 ec7940_1890_1_339 Bool.false Bool.false (ec7940_1890_1_552 p)

private theorem ec7940_1890_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_297 ec7940_1890_1_327) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_498 p (ec7940_1890_1_541 p)

private theorem ec7940_1890_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_226 ec7940_1890_1_242) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_536 p (ec7940_1890_1_528 p)

private theorem ec7940_1890_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_336 ec7940_1890_1_339) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_553 p (ec7940_1890_1_509 p)

private theorem ec7940_1890_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) ec7940_1890_1_362 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_353 ec7940_1890_1_362) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_378 p ec7940_1890_1_353 ec7940_1890_1_362 Bool.false Bool.true (ec7940_1890_1_556 p)

private theorem ec7940_1890_1_558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_254 ec7940_1890_1_302) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_497 p (ec7940_1890_1_555 p)

private theorem ec7940_1890_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_369 p) (Nat.add ec7940_1890_1_337 ec7940_1890_1_343) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_546 p (ec7940_1890_1_554 p)

private theorem ec7940_1890_1_560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1890_1_390 p) (Nat.add ec7940_1890_1_328 ec7940_1890_1_334) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1890_1_530 p (ec7940_1890_1_558 p)

private theorem ec7940_1890_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1890_1_275 p) (ec7940_1890_1_171 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1890_1_275 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1890_1_275 p) (ec7940_1890_1_171 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec7940_1890_1_171 p) (ec7940_1890_1_275 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec7940_1890_1_275 p) (ec7940_1890_1_171 p) h) (ec7940_1890_1_172 p).1

private theorem ec7940_1890_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1890_1_275 p) (ec7940_1890_1_171 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_201 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1890_1_275 p) (ec7940_1890_1_171 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_1890_1_201 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1890_1_201 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec7940_1890_1_277 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1890_1_183 p) (ec7940_1890_1_201 p)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1890_1_173 p)).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_280 p) (ec7940_1890_1_277 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_279 p) (ec7940_1890_1_280 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_181 p) (ec7940_1890_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_166 p) (ec7940_1890_1_181 p) ((ec7940_1890_1_158 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1890_1_7 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec7940_1890_1_34 p) ec7940_1890_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 15))).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1890_1_181 p) (ec7940_1890_1_166 p) (ec7940_1890_1_175 p))) (ec7940_1890_1_561 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1890_1_279 p) (ec7940_1890_1_280 p) (ec7940_1890_1_342 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1890_1_280 p) (ec7940_1890_1_277 p) (ec7940_1890_1_269 p))))

private theorem ec7940_1890_1_563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1890_1_275 p) (ec7940_1890_1_171 p)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1890_1_34 p) (ec7940_1890_1_201 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1890_1_275 p) (ec7940_1890_1_171 p))) ↦ (ec7940_1890_1_217 p).1 (ec7940_1890_1_387 p) (ec7940_1890_1_562 p h)

private theorem ec7940_1890_1_564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real Real.instLE (ec7940_1890_1_275 p) (ec7940_1890_1_171 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real Real.instLE (ec7940_1890_1_275 p) (ec7940_1890_1_171 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 17423708) ec7940_1890_1_156 (ec7940_1890_1_364 p) (Nat.add ec7940_1890_1_384 ec7940_1890_1_397) (ec7940_1890_1_378 p ec7940_1890_1_384 ec7940_1890_1_397 Bool.true Bool.true (ec7940_1890_1_378 p ec7940_1890_1_351 ec7940_1890_1_356 Bool.true Bool.false (ec7940_1890_1_378 p ec7940_1890_1_329 ec7940_1890_1_338 Bool.true Bool.true (ec7940_1890_1_378 p ec7940_1890_1_307 ec7940_1890_1_184 Bool.false Bool.true (ec7940_1890_1_372 p ec7940_1890_1_301 Bool.false (nat_lit 6399) (ec7940_1890_1_440 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec7940_1890_1_201 p) (ec7940_1890_1_115 p) (ec7940_1890_1_562 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec7940_1890_1_46 (ec7940_1890_1_299 p) (Nat.add ec7940_1890_1_119 ec7940_1890_1_109) (ec7940_1890_1_201 p) (ec7940_1890_1_115 p) (ec7940_1890_1_56 ec7940_1890_1_18) (ec7940_1890_1_61 ec7940_1890_1_8) (ec7940_1890_1_303 p ec7940_1890_1_18 (ec7940_1890_1_201 p) (ec7940_1890_1_235 p) (ec7940_1890_1_308 p)) (ec7940_1890_1_304 p ec7940_1890_1_8 (ec7940_1890_1_115 p) (ec7940_1890_1_145 p) (ec7940_1890_1_349 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1890_1_305 p) ec7940_1890_1_119 ec7940_1890_1_109 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1890_1_305 p) (ec7940_1890_1_201 p) (ec7940_1890_1_132 p) ec7940_1890_1_86 ec7940_1890_1_66 (ec7940_1890_1_304 p ec7940_1890_1_18 (ec7940_1890_1_201 p) (ec7940_1890_1_235 p) (ec7940_1890_1_308 p)) (ec7940_1890_1_303 p (nat_lit 1) (ec7940_1890_1_132 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1890_1_358 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1890_1_195 p) (ec7940_1890_1_123 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.capacity p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1890_1_196 p) (ec7940_1890_1_195 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec7940_1890_1_23 p) (ec7940_1890_1_131 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1890_1_55 (ec7940_1890_1_23 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec7940_1890_1_20 ec7940_1890_1_121 (Nat.add ec7940_1890_1_84 ec7940_1890_1_98) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1890_1_55 (nat_lit 0) (ec7940_1890_1_40 ec7940_1890_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1890_1_154) (ec7940_1890_1_140 ec7940_1890_1_5 ec7940_1890_1_55 ec7940_1890_1_76 ec7940_1890_1_150) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1890_1_154 ec7940_1890_1_84 ec7940_1890_1_98 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1890_1_154 ec7940_1890_1_68 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1890_1_154 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1890_1_37 (nat_lit 0) ec7940_1890_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1890_1_154) (ec7940_1890_1_152 (nat_lit 1) ec7940_1890_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec7940_1890_1_272) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1890_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1890_1_37) ec7940_1890_1_55 ec7940_1890_1_71 ec7940_1890_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1890_1_154 ec7940_1890_1_37 ec7940_1890_1_51 (nat_lit 100) (ec7940_1890_1_140 (nat_lit 1) ec7940_1890_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec7940_1890_1_272)) (ec7940_1890_1_152 ec7940_1890_1_5 ec7940_1890_1_55 ec7940_1890_1_76 ec7940_1890_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1890_1_55 ec7940_1890_1_37 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1890_1_24))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_1890_1_24 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base_ge p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1890_1_195 p) (ec7940_1890_1_196 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base p) (ec7940_1890_1_131 p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1890_1_305 p) (ec7940_1890_1_132 p) (ec7940_1890_1_115 p) ec7940_1890_1_64 ec7940_1890_1_79 (ec7940_1890_1_304 p (nat_lit 1) (ec7940_1890_1_132 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1890_1_358 p)) (ec7940_1890_1_303 p ec7940_1890_1_8 (ec7940_1890_1_115 p) (ec7940_1890_1_145 p) (ec7940_1890_1_349 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1890_1_115 p)).2)))))) (ec7940_1890_1_487 p)) (ec7940_1890_1_544 p)) (ec7940_1890_1_559 p)) (ec7940_1890_1_557 p (ec7940_1890_1_378 p ec7940_1890_1_344 ec7940_1890_1_346 Bool.false Bool.true (ec7940_1890_1_550 p (ec7940_1890_1_372 p ec7940_1890_1_323 Bool.false (nat_lit 6399) (ec7940_1890_1_540 p ((ec7940_1890_1_251 p).2.2.2.2.2.2.2.2.2.2.1 ((ec7940_1890_1_251 p).1 (ec7940_1890_1_563 p h) (ec7940_1890_1_398 p)))))) (ec7940_1890_1_378 p ec7940_1890_1_331 ec7940_1890_1_321 Bool.false Bool.true (ec7940_1890_1_372 p ec7940_1890_1_330 Bool.false (nat_lit 6399) (ec7940_1890_1_516 p ((ec7940_1890_1_217 p).2.2.2.2.2.2.2.2.2.2.1 (ec7940_1890_1_563 p h)))) (ec7940_1890_1_372 p ec7940_1890_1_320 Bool.true (nat_lit 6399) (ec7940_1890_1_543 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 3) (ec7940_1890_1_166 p) (ec7940_1890_1_255 p) (ec7940_1890_1_400 p) (ec7940_1890_1_501 p (ec7940_1890_1_394 p ec7940_1890_1_340 ec7940_1890_1_348 Bool.true Bool.false (ec7940_1890_1_394 p ec7940_1890_1_318 ec7940_1890_1_309 Bool.true Bool.false (ec7940_1890_1_394 p ec7940_1890_1_237 ec7940_1890_1_258 Bool.true Bool.false (ec7940_1890_1_513 p (ec7940_1890_1_561 p h)) (ec7940_1890_1_466 p)) (ec7940_1890_1_551 p)) (ec7940_1890_1_560 p)))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem mass_bound_q846_oai :
    (((p.base ^ (7 * rounds p + 13)) ^ (total p).deg : ℕ) : ℝ) ≤
      Real.exp (p.m * (p.B : ℝ) ^ 30) := by
  change ((((p.base ^ (7 * rounds p + 13)) ^ (2 * p.k)) : ℕ) : ℝ) ≤ _
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec7940_1890_1_275 p) (ec7940_1890_1_171 p)) (ec7940_1890_1_564 p))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.mass_bound_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.mass_bound_q846_oai
