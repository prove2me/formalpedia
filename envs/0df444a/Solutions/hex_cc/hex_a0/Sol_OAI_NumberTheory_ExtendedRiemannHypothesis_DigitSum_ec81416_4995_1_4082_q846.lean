-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4082_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:52:52.160781+00:00
-- url     : https://prove2.me/submissions/4265bba0-cd78-4431-b0ad-1244bb00e7fc

import Lean
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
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
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_86.hex_0c.Def_OAIQ846ER027
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
import Theorems.hex_fc.hex_fd.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_3954_q846
import Theorems.hex_f5.hex_b3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_3962_q846
import Theorems.hex_01.hex_20.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_mul_q846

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

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem div (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
    (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x / y) 1 (s != t) (n * q) (d * p) := by
  rw [div_eq_mul_inv]; exact mul_q846 _ _ _ _ _ _ _ _ h (inv _ _ _ _ g)

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem rpow_rules (b : Bool) (x y : ℝ) :
    (0 ≤ x → 0 ≤ x ^ y) ∧ (0 < x → 0 < x ^ y) ∧
    (0 ≤ x → L b (x ^ y) = y * L b x) ∧
    (0 ≤ y → y ≤ 0 → x ^ y = 1) ∧
    (0 ≤ x → x ≤ 0 → y < 0 → x ^ y = 0) ∧
    (0 ≤ x → x ≤ 0 → 0 < y → x ^ y = 0) := by
  refine ⟨fun h => Real.rpow_nonneg h _, fun h => Real.rpow_pos_of_pos h _, ?_,
    fun h k => by simp [le_antisymm k h],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne']⟩
  intro h
  rcases h.eq_or_lt with h|h
  · by_cases e : y = 0
    · simp [e, L_eq]
    · simp [← h, Real.zero_rpow e, L_eq]
  · rw [L_eq, L_eq, Real.log_rpow h, mul_div_assoc]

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

theorem sqrt_rule (x : ℝ) :
    Real.sqrt x = (max 0 x) ^ (1 / (2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  rcases le_total 0 x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]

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

theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

Asymptotic estimates here use the `scl` tactic from OAI.NumberTheory.Transcendence.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

variable {sa : ScaleParams}

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

private theorem ec81416_4995_1_92 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec81416_4995_1_116 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec81416_4995_1_146 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec81416_4995_1_92 (nat_lit 0)

private theorem ec81416_4995_1_155 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec81416_4995_1_146 (nat_lit 0)

private theorem ec81416_4995_1_159 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec81416_4995_1_116 (nat_lit 64)

private theorem ec81416_4995_1_172 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec81416_4995_1_116 (nat_lit 0)

private theorem ec81416_4995_1_214 :
    ∀ (y : Real), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 y)) (And (@LE.le Real Real.instLE y (@Max.max Real Real.instMax ec81416_4995_1_177 y)) (And (@LE.le Real Real.instLE ec81416_4995_1_177 y → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 y) y) (@LE.le Real Real.instLE y ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 y) ec81416_4995_1_177))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules ec81416_4995_1_177

private theorem ec81416_4995_1_296 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s ec81416_4995_1_218 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_312 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec81416_4995_1_218 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_336 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_365 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_368 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_524 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_273 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec81416_4995_1_529 :
    @LE.le Real Real.instLE ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec81416_4995_1_969 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec81416_4995_1_741) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec81416_4995_1_153)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec81416_4995_1_741 ec81416_4995_1_153 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec81416_4995_1_1063 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec81416_4995_1_1049

private theorem ec81416_4995_1_1076 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec81416_4995_1_153 ec81416_4995_1_741) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@bne Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) Bool.false Bool.false) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 1)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 2)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.div ec81416_4995_1_153 ec81416_4995_1_741 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 2) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec81416_4995_1_1217 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

private theorem ec81416_4995_1_1222 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112

private theorem ec81416_4995_1_1224 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112

private theorem ec81416_4995_1_1226 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

private theorem ec81416_4995_1_1227 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 ec81416_4995_1_147 ec81416_4995_1_1127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

private theorem ec81416_4995_1_1228 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 ec81416_4995_1_134 ec81416_4995_1_1112 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112

private theorem ec81416_4995_1_1237 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1221

private theorem ec81416_4995_1_1239 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1221

private theorem ec81416_4995_1_1254 :
    ∀ (D : Nat) (c x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_4995_1_1250 D c) → @LE.le Real Real.instLE y (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1257 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (ec81416_4995_1_1250 D c) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1261 :
    ∀ (D : Nat) (c x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_4995_1_1250 D c) → @LE.le Real Real.instLE x (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1269 :
    ∀ (D : Nat) (c x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_4995_1_1250 D c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_4995_1_1250 D c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_4995_1_1250 D c)) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec81416_4995_1_1250 D c) (nat_lit 1048576)

private theorem ec81416_4995_1_1277 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n x → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) x :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1281 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1292 :
    ∀ (D : Nat) (c c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1531 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

private theorem ec81416_4995_1_1536 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_130 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

private theorem ec81416_4995_1_1537 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_130 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

private theorem ec81416_4995_1_1749 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1750 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) d t :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1751 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1753 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1756 :
    ∀ (D : Nat) (c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_1754 D c)

private theorem ec81416_4995_1_1757 :
    ∀ (D : Nat) (c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_1754 D c) (Nat.add k l) Bool.false :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_1754 D c)

private theorem ec81416_4995_1_1872 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 ec81416_4995_1_88 ec81416_4995_1_489 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489 ec81416_4995_1_1227

private theorem ec81416_4995_1_1875 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 ec81416_4995_1_70 ec81416_4995_1_433 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 ec81416_4995_1_70 ec81416_4995_1_763 ec81416_4995_1_433 ec81416_4995_1_1228

private theorem ec81416_4995_1_1915 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (ec81416_4995_1_617 D c) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1254 D c ec81416_4995_1_963 (ec81416_4995_1_617 D c) (ec81416_4995_1_1257 D c)

private theorem ec81416_4995_1_1920 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE ec81416_4995_1_963 (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1261 D c ec81416_4995_1_963 (ec81416_4995_1_617 D c) (ec81416_4995_1_1257 D c)

private theorem ec81416_4995_1_2037 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_56 ec81416_4995_1_429 :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)

private theorem ec81416_4995_1_2093 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4995_1_174 D)) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ (ec81416_4995_1_1269 D c (ec81416_4995_1_174 D) (ec81416_4995_1_1254 D c (ec81416_4995_1_148 c) (ec81416_4995_1_246 D) (ec81416_4995_1_1915 D c))).1

private theorem ec81416_4995_1_2106 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_97 ec81416_4995_1_1073 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1750 D c ec81416_4995_1_97 (ec81416_4995_1_1250 D c) ec81416_4995_1_1073 (ec81416_4995_1_1753 D c)

private theorem ec81416_4995_1_2108 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_741) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ (ec81416_4995_1_1269 D c ec81416_4995_1_741 (ec81416_4995_1_1254 D c ec81416_4995_1_263 ec81416_4995_1_779 (ec81416_4995_1_1920 D c))).1

private theorem ec81416_4995_1_2149 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_48 ec81416_4995_1_493 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1750 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2106 D c)

private theorem ec81416_4995_1_2203 :
    @LT.lt Real Real.instLT ec81416_4995_1_819 ec81416_4995_1_288 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 (Nat.add ec81416_4995_1_440 ec81416_4995_1_307) ec81416_4995_1_819 ec81416_4995_1_288 (Nat.mul (nat_lit 10) ec81416_4995_1_363) (Nat.mul (nat_lit 7) ec81416_4995_1_233) (ec81416_4995_1_1237 ec81416_4995_1_763 ec81416_4995_1_363 (nat_lit 10) (ec81416_4995_1_1226 ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489 ec81416_4995_1_1227)) (ec81416_4995_1_1239 ec81416_4995_1_153 ec81416_4995_1_233 (nat_lit 7) (ec81416_4995_1_1217 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_4995_1_1872)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1221 ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_440 ec81416_4995_1_307 (ec81416_4995_1_1239 ec81416_4995_1_763 ec81416_4995_1_377 (nat_lit 100) (ec81416_4995_1_1217 ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489 ec81416_4995_1_1227)) (ec81416_4995_1_1237 ec81416_4995_1_153 ec81416_4995_1_182 (nat_lit 70) (ec81416_4995_1_1226 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_4995_1_1872)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec81416_4995_1_2206 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_763 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 (Nat.add ec81416_4995_1_530 ec81416_4995_1_769) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_763 (nat_lit 0) (ec81416_4995_1_162 ec81416_4995_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec81416_4995_1_1220) (ec81416_4995_1_1222 ec81416_4995_1_70 ec81416_4995_1_763 ec81416_4995_1_433 ec81416_4995_1_1228) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_4995_1_1220 ec81416_4995_1_530 ec81416_4995_1_769 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_4995_1_1220 ec81416_4995_1_360 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec81416_4995_1_1220 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec81416_4995_1_1220) (ec81416_4995_1_1224 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec81416_4995_1_1875) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1220 ec81416_4995_1_254 ec81416_4995_1_805 ec81416_4995_1_334 ec81416_4995_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1220 ec81416_4995_1_153 ec81416_4995_1_213 (nat_lit 69) (ec81416_4995_1_1222 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec81416_4995_1_1875)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1220 ec81416_4995_1_763 ec81416_4995_1_345 (nat_lit 100) (ec81416_4995_1_1224 ec81416_4995_1_70 ec81416_4995_1_763 ec81416_4995_1_433 ec81416_4995_1_1228)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))

private theorem ec81416_4995_1_2214 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) (Nat.add ec81416_4995_1_526 ec81416_4995_1_737) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) (nat_lit 0) (ec81416_4995_1_161 ec81416_4995_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_1535 D c)) (ec81416_4995_1_1536 D c ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_1535 D c) ec81416_4995_1_526 ec81416_4995_1_737 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_1535 D c) ec81416_4995_1_346 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_1535 D c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_1535 D c)) (ec81416_4995_1_1537 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_4995_1_2037 D c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_1535 D c) ec81416_4995_1_292 (ec81416_4995_1_1250 D c) ec81416_4995_1_348 ec81416_4995_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_1535 D c) ec81416_4995_1_153 ec81416_4995_1_223 (nat_lit 1048576) (ec81416_4995_1_1536 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_4995_1_2037 D c))) (ec81416_4995_1_1537 D c ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)) (ec81416_4995_1_1269 D c ec81416_4995_1_153 (ec81416_4995_1_1261 D c ec81416_4995_1_263 ec81416_4995_1_779 (ec81416_4995_1_1920 D c))).1)))

private theorem ec81416_4995_1_2216 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1749 D c

private theorem ec81416_4995_1_2217 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1753 D c

private theorem ec81416_4995_1_2218 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4995_1_174 D)) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2093 D c

private theorem ec81416_4995_1_2219 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_741) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2108 D c

private theorem ec81416_4995_1_2220 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1751 D c

private theorem ec81416_4995_1_2224 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n x → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) x :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1277 D c

private theorem ec81416_4995_1_2225 :
    ∀ (D : Nat) (c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1756 D c

private theorem ec81416_4995_1_2226 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_97 ec81416_4995_1_1073 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2106 D c

private theorem ec81416_4995_1_2227 :
    ∀ (D : Nat) (c c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1292 D c

private theorem ec81416_4995_1_2231 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2214 D c

private theorem ec81416_4995_1_2232 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1281 D c

private theorem ec81416_4995_1_2233 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_48 ec81416_4995_1_493 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2149 D c

private theorem ec81416_4995_1_2234 :
    ∀ (D : Nat) (c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_1754 D c) (Nat.add k l) Bool.false :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1757 D c

private theorem ec81416_4995_1_2239 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i))) (And (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i))) (And (@LE.le Real Real.instLE ec81416_4995_1_177 (ec81416_4995_1_2229 i) → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) (ec81416_4995_1_2229 i)) (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) ec81416_4995_1_177))) :=
  fun (i : Nat) ↦ ec81416_4995_1_214 (ec81416_4995_1_2229 i)

private theorem ec81416_4995_1_2243 :
    ∀ (i : Nat), @Eq Real (Real.sqrt (ec81416_4995_1_2229 i)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2229 i)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sqrt_rule (ec81416_4995_1_2229 i)

private theorem ec81416_4995_1_2247 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i))) (And (@LE.le Real Real.instLE ec81416_4995_1_177 (ec81416_4995_1_2229 i) → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) (ec81416_4995_1_2229 i)) (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) ec81416_4995_1_177)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2239 i).2

private theorem ec81416_4995_1_2248 :
    ∀ (i : Nat), @LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2239 i).1

private theorem ec81416_4995_1_2250 :
    ∀ (i : Nat) (k : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) k (ec81416_4995_1_2229 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add k (ec81416_4995_1_2229 i)) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule k (ec81416_4995_1_2229 i)

private theorem ec81416_4995_1_2254 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i))) (And (@LE.le Real Real.instLE (ec81416_4995_1_2242 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i))) (And (@LE.le Real Real.instLE ec81416_4995_1_177 (ec81416_4995_1_2242 i) → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) (ec81416_4995_1_2242 i)) (@LE.le Real Real.instLE (ec81416_4995_1_2242 i) ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) ec81416_4995_1_177))) :=
  fun (i : Nat) ↦ ec81416_4995_1_214 (ec81416_4995_1_2242 i)

private theorem ec81416_4995_1_2257 :
    ∀ (i : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2245 i)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2245 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2245 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  fun (i : Nat) ↦ ec81416_4995_1_172 (ec81416_4995_1_2245 i)

private theorem ec81416_4995_1_2262 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2247 i).1

private theorem ec81416_4995_1_2264 :
    ∀ (i : Nat), @LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2254 i).1

private theorem ec81416_4995_1_2283 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_4995_1_2237 i) ec81416_4995_1_1049

private theorem ec81416_4995_1_2284 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2283 i).2

private theorem ec81416_4995_1_2287 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_4995_1_2256 i) ec81416_4995_1_1049

private theorem ec81416_4995_1_2289 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_127 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)

private theorem ec81416_4995_1_2291 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) ec81416_4995_1_127 (ec81416_4995_1_2261 k) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)

private theorem ec81416_4995_1_2294 :
    ∀ (i : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2278 i)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2278 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2278 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  fun (i : Nat) ↦ ec81416_4995_1_155 (ec81416_4995_1_2278 i)

private theorem ec81416_4995_1_2296 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_127 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)

private theorem ec81416_4995_1_2305 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2287 i).2

private theorem ec81416_4995_1_2315 :
    ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2303 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2303 k)

private theorem ec81416_4995_1_2344 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (ec81416_4995_1_2265 i)) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_4995_1_1063 (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_4995_1_1076

private theorem ec81416_4995_1_2368 :
    ∀ (D i : Nat) (k : Real), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast D) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2286 i k)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2286 i k) → @LE.le Real Real.instLE (ec81416_4995_1_2286 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast D) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (D i : Nat) (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec81416_4995_1_2286 i k) D).2.2

private theorem ec81416_4995_1_2372 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (ec81416_4995_1_2281 i)) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_4995_1_1063 (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_4995_1_1076

private theorem ec81416_4995_1_2376 :
    ∀ (i : Nat) (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2259 i k) ec81416_4995_1_144)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_4995_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2259 i k))) :=
  fun (i : Nat) (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec81416_4995_1_2259 i k) ec81416_4995_1_144 ((by decide +kernel))).2.2.1

private theorem ec81416_4995_1_2377 :
    ∀ (D i : Nat) (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast D) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2286 i k))) :=
  fun (D i : Nat) (k : Real) ↦ (ec81416_4995_1_2368 D i k).1

private theorem ec81416_4995_1_2393 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2284 i).2.1 (ec81416_4995_1_2248 i)

private theorem ec81416_4995_1_2404 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_357 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)

private theorem ec81416_4995_1_2405 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)

private theorem ec81416_4995_1_2407 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2242 i) (ec81416_4995_1_2273 i) (ec81416_4995_1_2243 i)

private theorem ec81416_4995_1_2410 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2305 i).2.1 (ec81416_4995_1_2264 i)

private theorem ec81416_4995_1_2415 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_357 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)

private theorem ec81416_4995_1_2416 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_357 (ec81416_4995_1_2369 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)

private theorem ec81416_4995_1_2419 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_124 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)

private theorem ec81416_4995_1_2421 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_296 (ec81416_4995_1_2409 i k)

private theorem ec81416_4995_1_2422 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) d t :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_336 (ec81416_4995_1_2409 i k)

private theorem ec81416_4995_1_2423 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 d) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_368 (ec81416_4995_1_2409 i k)

private theorem ec81416_4995_1_2427 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2428 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2431 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)

private theorem ec81416_4995_1_2432 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2434 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 d) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_365 (ec81416_4995_1_2409 i k)

private theorem ec81416_4995_1_2435 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2436 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2439 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_124 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)

private theorem ec81416_4995_1_2441 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2424 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2424 i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2424 i k) (Nat.add k_1 l) Bool.true :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2424 i k)

private theorem ec81416_4995_1_2444 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2429 i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2429 i k)

private theorem ec81416_4995_1_2445 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2429 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2429 i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2429 i k)

private theorem ec81416_4995_1_2450 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2429 i k)

private theorem ec81416_4995_1_2461 :
    ∀ (i : Nat) (k : Real), (@LE.le Real Real.instLE (ec81416_4995_1_2321 i k) (ec81416_4995_1_2300 i) → False) → @LT.lt Real Real.instLT (ec81416_4995_1_2300 i) (ec81416_4995_1_2321 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2321 i k) (ec81416_4995_1_2300 i)

private theorem ec81416_4995_1_2478 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) ec81416_4995_1_52 ec81416_4995_1_447 :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)

private theorem ec81416_4995_1_2588 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_211 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)

private theorem ec81416_4995_1_2589 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_64 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2232 D c (nat_lit 2) (ec81416_4995_1_64 i) (@id (ec81416_4995_1_1300 D c (ec81416_4995_1_64 i)) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec81416_4995_1_62 (ec81416_4995_1_1381 D c) (ec81416_4995_1_1441 D c) i genericMarker.1.2.1.1.1.1))

private theorem ec81416_4995_1_2590 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)

private theorem ec81416_4995_1_2591 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_211 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)

private theorem ec81416_4995_1_2592 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)

private theorem ec81416_4995_1_2605 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2606 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2612 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2597 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2597 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2597 i k)

private theorem ec81416_4995_1_2615 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_226 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2616 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_226 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2626 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2601 i k)

private theorem ec81416_4995_1_2629 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_4995_1_2279 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_4995_1_2265 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_4995_1_2344 i)

private theorem ec81416_4995_1_2630 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2601 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2601 i k)

private theorem ec81416_4995_1_2633 :
    ∀ (i : Nat) (k y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2601 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2601 i k) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2601 i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec81416_4995_1_2651 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_4995_1_2302 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_4995_1_2281 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_4995_1_2302 i) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_4995_1_2372 i)

private theorem ec81416_4995_1_2672 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2232 D c (nat_lit 1) (ec81416_4995_1_2245 i) (ec81416_4995_1_2589 D c i genericMarker)

private theorem ec81416_4995_1_2711 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_242 ec81416_4995_1_1362 :=
  fun (i : Nat) ↦ ec81416_4995_1_2405 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)

private theorem ec81416_4995_1_2725 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) ec81416_4995_1_87 ec81416_4995_1_413 :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)

private theorem ec81416_4995_1_2727 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2224 D c (nat_lit 1) (ec81416_4995_1_2272 i) (ec81416_4995_1_2672 D c i genericMarker)

private theorem ec81416_4995_1_2728 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2227 D c (ec81416_4995_1_2245 i) (ec81416_4995_1_2231 D c) (ec81416_4995_1_2224 D c (nat_lit 2) (ec81416_4995_1_2245 i) (ec81416_4995_1_2589 D c i genericMarker))

private theorem ec81416_4995_1_2729 :
    ∀ (i : Nat), @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) (ec81416_4995_1_2242 i) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2254 i).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) ((ec81416_4995_1_2283 i).1 (ec81416_4995_1_2248 i)) (ec81416_4995_1_2407 i))

private theorem ec81416_4995_1_2734 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) ec81416_4995_1_105 (ec81416_4995_1_2312 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2422 i k ec81416_4995_1_105 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k) (ec81416_4995_1_2421 i k)

private theorem ec81416_4995_1_2740 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2259 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 ec81416_4995_1_105) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2434 i k ec81416_4995_1_105 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k) (ec81416_4995_1_2421 i k)

private theorem ec81416_4995_1_2744 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2728 D c i genericMarker)

private theorem ec81416_4995_1_2755 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2224 D c (nat_lit 0) (ec81416_4995_1_2299 i) (ec81416_4995_1_2232 D c (nat_lit 0) (ec81416_4995_1_2272 i) (ec81416_4995_1_2672 D c i genericMarker))

private theorem ec81416_4995_1_2756 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2227 D c (ec81416_4995_1_2272 i) (ec81416_4995_1_2231 D c) (ec81416_4995_1_2727 D c i genericMarker)

private theorem ec81416_4995_1_2759 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_143 ec81416_4995_1_828 :=
  fun (i : Nat) ↦ ec81416_4995_1_2405 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i)

private theorem ec81416_4995_1_2775 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_124 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2419 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284)) (ec81416_4995_1_2725 i k)

private theorem ec81416_4995_1_2789 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2237 i) (ec81416_4995_1_2245 i) ((ec81416_4995_1_2247 i).2.1 (ec81416_4995_1_2744 D c i genericMarker))

private theorem ec81416_4995_1_2806 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) (ec81416_4995_1_2245 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 ec81416_4995_1_12) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2423 i k ec81416_4995_1_12 (ec81416_4995_1_2245 i) (ec81416_4995_1_2246 k) (ec81416_4995_1_2734 i k)

private theorem ec81416_4995_1_2807 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) ec81416_4995_1_12 (ec81416_4995_1_2246 k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2422 i k ec81416_4995_1_12 (ec81416_4995_1_2245 i) (ec81416_4995_1_2246 k) (ec81416_4995_1_2734 i k)

private theorem ec81416_4995_1_2809 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) ec81416_4995_1_121 (ec81416_4995_1_2350 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2592 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)

private theorem ec81416_4995_1_2811 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_138 (ec81416_4995_1_2504 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2606 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)

private theorem ec81416_4995_1_2812 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_72 ec81416_4995_1_512 :=
  fun (i : Nat) ↦ ec81416_4995_1_2405 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)

private theorem ec81416_4995_1_2821 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2273 i)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2256 i) (ec81416_4995_1_2273 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2256 i) (ec81416_4995_1_2242 i) (ec81416_4995_1_2273 i) (ec81416_4995_1_2729 i) (ec81416_4995_1_2243 i))

private theorem ec81416_4995_1_2830 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)

private theorem ec81416_4995_1_2832 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_734 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)

private theorem ec81416_4995_1_2837 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)

private theorem ec81416_4995_1_2839 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)

private theorem ec81416_4995_1_2840 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2836 D c i k)

private theorem ec81416_4995_1_2841 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2836 D c i k)

private theorem ec81416_4995_1_2842 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2836 D c i k)

private theorem ec81416_4995_1_2844 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2836 D c i k)

private theorem ec81416_4995_1_2846 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2836 D c i k)

private theorem ec81416_4995_1_2849 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2836 D c i k)

private theorem ec81416_4995_1_2850 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2836 D c i k)

private theorem ec81416_4995_1_2863 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) ec81416_4995_1_153 ec81416_4995_1_778 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_778) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2850 D c i k ec81416_4995_1_153 ec81416_4995_1_778

private theorem ec81416_4995_1_2864 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) ec81416_4995_1_763 ec81416_4995_1_979 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_763) (Nat.mul n ec81416_4995_1_979) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2850 D c i k ec81416_4995_1_763 ec81416_4995_1_979

private theorem ec81416_4995_1_2873 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) k (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2423 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2807 i k)

private theorem ec81416_4995_1_2897 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_357 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2415 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4995_1_2812 i)

private theorem ec81416_4995_1_2926 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)

private theorem ec81416_4995_1_2927 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_732 d) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)

private theorem ec81416_4995_1_2928 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) d t :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)

private theorem ec81416_4995_1_2929 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) ec81416_4995_1_21 ec81416_4995_1_496 :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2592 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k)

private theorem ec81416_4995_1_2930 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_732 d) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)

private theorem ec81416_4995_1_2932 :
    ∀ (D i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2925 D i k)

private theorem ec81416_4995_1_2936 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2925 D i k)

private theorem ec81416_4995_1_2939 :
    ∀ (D i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2925 D i k)

private theorem ec81416_4995_1_2940 :
    ∀ (D i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) (Nat.add k_1 l) Bool.false :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2925 D i k)

private theorem ec81416_4995_1_2960 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_42 (ec81416_4995_1_2438 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2606 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)

private theorem ec81416_4995_1_3042 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ (ec81416_4995_1_2305 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2242 i) (ec81416_4995_1_2256 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) ((ec81416_4995_1_2284 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2237 i) (ec81416_4995_1_2728 D c i genericMarker) (ec81416_4995_1_2262 i))) (ec81416_4995_1_2407 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2256 i) (ec81416_4995_1_2242 i) (ec81416_4995_1_2729 i)))

private theorem ec81416_4995_1_3091 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_256 (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (Nat.add ec81416_4995_1_872 ec81416_4995_1_908) ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (Nat.mul (nat_lit 2097152) ec81416_4995_1_305) (ec81416_4995_1_247 ec81416_4995_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2222 D c) ec81416_4995_1_153 ec81416_4995_1_305 (nat_lit 2097152) (ec81416_4995_1_2216 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2220 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2222 D c) ec81416_4995_1_872 ec81416_4995_1_908 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2222 D c) ec81416_4995_1_808 Bool.false (nat_lit 1048575) (ec81416_4995_1_2234 D c ec81416_4995_1_270 ec81416_4995_1_741 ec81416_4995_1_409 ec81416_4995_1_488 (ec81416_4995_1_2225 D c ec81416_4995_1_153 ec81416_4995_1_351 (nat_lit 2) (ec81416_4995_1_2220 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_4995_1_741 ec81416_4995_1_270 ec81416_4995_1_969))) (ec81416_4995_1_2234 D c ec81416_4995_1_777 (ec81416_4995_1_2230 D c) ec81416_4995_1_543 ec81416_4995_1_534 (ec81416_4995_1_2225 D c ec81416_4995_1_741 ec81416_4995_1_414 (nat_lit 1048576) (ec81416_4995_1_2220 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (ec81416_4995_1_2219 D c)))) (ec81416_4995_1_2755 D c i genericMarker)

private theorem ec81416_4995_1_3145 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 ec81416_4995_1_715) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2839 D c i k ec81416_4995_1_715 (ec81416_4995_1_2299 i) (ec81416_4995_1_2799 D c i k) (ec81416_4995_1_2837 D c i k)

private theorem ec81416_4995_1_3146 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_715 (ec81416_4995_1_2799 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2830 D c i k ec81416_4995_1_715 (ec81416_4995_1_2299 i) (ec81416_4995_1_2799 D c i k) (ec81416_4995_1_2837 D c i k)

private theorem ec81416_4995_1_3149 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) (Nat.add ec81416_4995_1_760 ec81416_4995_1_533) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2429 i k) (ec81416_4995_1_2268 i k) (ec81416_4995_1_2259 i k) ec81416_4995_1_760 ec81416_4995_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2429 i k) k (ec81416_4995_1_2245 i) ec81416_4995_1_338 ec81416_4995_1_436 (ec81416_4995_1_2434 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2807 i k)) (ec81416_4995_1_2434 i k ec81416_4995_1_12 (ec81416_4995_1_2245 i) (ec81416_4995_1_2246 k) (ec81416_4995_1_2734 i k))) (ec81416_4995_1_2423 i k ec81416_4995_1_105 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k) (ec81416_4995_1_2421 i k)) (ec81416_4995_1_2250 i k)

private theorem ec81416_4995_1_3154 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_679 (ec81416_4995_1_2888 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2928 D i k ec81416_4995_1_679 (ec81416_4995_1_2302 i) (ec81416_4995_1_2888 D i k) (ec81416_4995_1_2926 D i k)

private theorem ec81416_4995_1_3156 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) (ec81416_4995_1_2230 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 ec81416_4995_1_659) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2839 D c i k ec81416_4995_1_659 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2770 D i k) (ec81416_4995_1_3146 D c i k)

private theorem ec81416_4995_1_3159 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_659 (ec81416_4995_1_2770 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2830 D c i k ec81416_4995_1_659 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2770 D i k) (ec81416_4995_1_3146 D c i k)

private theorem ec81416_4995_1_3169 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_652 (ec81416_4995_1_2835 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2928 D i k ec81416_4995_1_652 (ec81416_4995_1_2307 i) (ec81416_4995_1_2835 D i k) (ec81416_4995_1_3154 D i k)

private theorem ec81416_4995_1_3171 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_593 (ec81416_4995_1_2733 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2830 D c i k ec81416_4995_1_593 (ec81416_4995_1_2383 i k) (ec81416_4995_1_2733 D i k) (ec81416_4995_1_3159 D c i k)

private theorem ec81416_4995_1_3189 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) ec81416_4995_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 ec81416_4995_1_460) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2839 D c i k ec81416_4995_1_460 ec81416_4995_1_763 (ec81416_4995_1_2724 D i k) (ec81416_4995_1_3171 D c i k)

private theorem ec81416_4995_1_3190 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_460 (ec81416_4995_1_2724 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2830 D c i k ec81416_4995_1_460 ec81416_4995_1_763 (ec81416_4995_1_2724 D i k) (ec81416_4995_1_3171 D c i k)

private theorem ec81416_4995_1_3194 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_542 (ec81416_4995_1_2808 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2928 D i k ec81416_4995_1_542 (ec81416_4995_1_2265 i) (ec81416_4995_1_2808 D i k) (ec81416_4995_1_3169 D i k)

private theorem ec81416_4995_1_3201 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_299 (ec81416_4995_1_2688 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2830 D c i k ec81416_4995_1_299 (ec81416_4995_1_174 D) (ec81416_4995_1_2688 D i k) (ec81416_4995_1_3190 D c i k)

private theorem ec81416_4995_1_3206 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_498 (ec81416_4995_1_2779 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2928 D i k ec81416_4995_1_498 (ec81416_4995_1_2272 i) (ec81416_4995_1_2779 D i k) (ec81416_4995_1_3194 D i k)

private theorem ec81416_4995_1_3208 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_203 (ec81416_4995_1_2671 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2830 D c i k ec81416_4995_1_203 ec81416_4995_1_741 (ec81416_4995_1_2671 D i k) (ec81416_4995_1_3201 D c i k)

private theorem ec81416_4995_1_3217 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_128 (ec81416_4995_1_2413 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2830 D c i k ec81416_4995_1_128 (ec81416_4995_1_2414 D i k) (ec81416_4995_1_2413 i k) (ec81416_4995_1_3208 D c i k)

private theorem ec81416_4995_1_3223 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_332 (ec81416_4995_1_2751 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2928 D i k ec81416_4995_1_332 (ec81416_4995_1_2279 i) (ec81416_4995_1_2751 D i k) (ec81416_4995_1_3206 D i k)

private theorem ec81416_4995_1_3233 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_51 ec81416_4995_1_487 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2830 D c i k ec81416_4995_1_51 (ec81416_4995_1_2353 i k) ec81416_4995_1_487 (ec81416_4995_1_3217 D c i k)

private theorem ec81416_4995_1_3240 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2839 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65969774922240)) (ec81416_4995_1_3233 D c i k)

private theorem ec81416_4995_1_3242 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_225 (ec81416_4995_1_2699 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2928 D i k ec81416_4995_1_225 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_2699 D i k) (ec81416_4995_1_3223 D i k)

private theorem ec81416_4995_1_3251 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_109 (ec81416_4995_1_2617 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2928 D i k ec81416_4995_1_109 (ec81416_4995_1_2297 i) (ec81416_4995_1_2617 D i k) (ec81416_4995_1_3242 D i k)

private theorem ec81416_4995_1_3263 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_32 (ec81416_4995_1_2361 i) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2928 D i k ec81416_4995_1_32 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2361 i) (ec81416_4995_1_3251 D i k)

private theorem ec81416_4995_1_3360 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (Nat.add ec81416_4995_1_551 ec81416_4995_1_1408) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) (nat_lit 0) (ec81416_4995_1_283 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2601 i k)) (ec81416_4995_1_2615 i k (nat_lit 1) (ec81416_4995_1_2353 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_4995_1_2960 i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2626 i k ec81416_4995_1_551 ec81416_4995_1_1408 Bool.false Bool.true (ec81416_4995_1_2633 i k ec81416_4995_1_273 (nat_lit 0) ec81416_4995_1_514 (ec81416_4995_1_2630 i k) (ec81416_4995_1_2616 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)) ec81416_4995_1_524) (ec81416_4995_1_2626 i k ec81416_4995_1_717 ec81416_4995_1_1119 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2601 i k) ec81416_4995_1_648 Bool.false (nat_lit 63) (ec81416_4995_1_2633 i k ec81416_4995_1_763 (nat_lit 0) ec81416_4995_1_601 (ec81416_4995_1_2630 i k) (ec81416_4995_1_2616 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)) ec81416_4995_1_2206)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2601 i k) ec81416_4995_1_1008 (ec81416_4995_1_2353 i k) ec81416_4995_1_910 ec81416_4995_1_382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2601 i k) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_478 ec81416_4995_1_635 (ec81416_4995_1_2615 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2601 i k) ec81416_4995_1_763 ec81416_4995_1_553 (nat_lit 64) (ec81416_4995_1_2615 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)))) (ec81416_4995_1_2616 i k (nat_lit 1) (ec81416_4995_1_2353 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_4995_1_2960 i k)) (ec81416_4995_1_92 (nat_lit 64) (nat_lit 0) ec81416_4995_1_153 (ec81416_4995_1_2321 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) (Nat.add ec81416_4995_1_733 ec81416_4995_1_531) ec81416_4995_1_261 (ec81416_4995_1_2321 i k) (Nat.mul (nat_lit 18446744073709551616) ec81416_4995_1_227) (ec81416_4995_1_168 ec81416_4995_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2424 i k) ec81416_4995_1_153 ec81416_4995_1_227 (nat_lit 18446744073709551616) (ec81416_4995_1_2775 i k)) (ec81416_4995_1_2439 i k ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2424 i k) ec81416_4995_1_733 ec81416_4995_1_531 Bool.true Bool.true (ec81416_4995_1_2441 i k ec81416_4995_1_262 (ec81416_4995_1_2321 i k) ec81416_4995_1_372 ec81416_4995_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2424 i k) ec81416_4995_1_153 ec81416_4995_1_230 (nat_lit 368934881474191032320) (ec81416_4995_1_2439 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284)) (ec81416_4995_1_2725 i k))) (ec81416_4995_1_2419 i k ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (Nat.add ec81416_4995_1_871 ec81416_4995_1_887) ec81416_4995_1_262 (ec81416_4995_1_2321 i k) (Nat.mul (nat_lit 368934881474191032320) ec81416_4995_1_391) (ec81416_4995_1_279 ec81416_4995_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2597 i k) ec81416_4995_1_153 ec81416_4995_1_391 (nat_lit 368934881474191032320) (ec81416_4995_1_2591 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec81416_4995_1_2929 i k))) (ec81416_4995_1_2588 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2597 i k) ec81416_4995_1_871 ec81416_4995_1_887 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2597 i k) ec81416_4995_1_801 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2597 i k) ec81416_4995_1_261 (ec81416_4995_1_2276 i k) ec81416_4995_1_443 ec81416_4995_1_523 (ec81416_4995_1_2612 i k ec81416_4995_1_153 ec81416_4995_1_306 (nat_lit 18446744073709551616) (ec81416_4995_1_2588 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec81416_4995_1_2929 i k))) (ec81416_4995_1_2591 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4995_1_261 (ec81416_4995_1_2272 i) (ec81416_4995_1_2276 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2272 i) ec81416_4995_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2272 i) ec81416_4995_1_261) (ec81416_4995_1_2299 i) ec81416_4995_1_1008 (ec81416_4995_1_159 (ec81416_4995_1_2272 i) ec81416_4995_1_153 (ec81416_4995_1_2756 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (Nat.add ec81416_4995_1_1380 ec81416_4995_1_1354) ec81416_4995_1_1008 (ec81416_4995_1_2299 i) (Nat.add ec81416_4995_1_578 ec81416_4995_1_705) (ec81416_4995_1_393 ec81416_4995_1_242) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2417 i) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_578 ec81416_4995_1_705 (ec81416_4995_1_2415 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)) (ec81416_4995_1_2432 i ec81416_4995_1_763 ec81416_4995_1_627 (nat_lit 64) (ec81416_4995_1_2415 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i)))) (ec81416_4995_1_2404 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)) (nat_lit 9) ((by decide +kernel)) (ec81416_4995_1_2428 i ec81416_4995_1_1380 ec81416_4995_1_1354 Bool.true Bool.true (ec81416_4995_1_2428 i ec81416_4995_1_720 ec81416_4995_1_1052 Bool.false Bool.true (ec81416_4995_1_2436 i ec81416_4995_1_656 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2417 i) ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_580 (nat_lit 0) (ec81416_4995_1_2404 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2417 i)) ec81416_4995_1_529)) (ec81416_4995_1_2436 i ec81416_4995_1_974 Bool.true (nat_lit 63) (ec81416_4995_1_2435 i ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_697 ec81416_4995_1_560 (ec81416_4995_1_2427 i ec81416_4995_1_763 ec81416_4995_1_621 (nat_lit 10) (ec81416_4995_1_2404 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i))) (ec81416_4995_1_2432 i ec81416_4995_1_153 ec81416_4995_1_415 (nat_lit 7) (ec81416_4995_1_2897 i)) ec81416_4995_1_2203))) (ec81416_4995_1_2428 i ec81416_4995_1_1048 ec81416_4995_1_671 Bool.true Bool.true (ec81416_4995_1_2436 i ec81416_4995_1_1005 Bool.true (nat_lit 9) (ec81416_4995_1_2435 i ec81416_4995_1_256 (ec81416_4995_1_2299 i) ec81416_4995_1_614 ec81416_4995_1_694 (ec81416_4995_1_2427 i ec81416_4995_1_153 ec81416_4995_1_511 (nat_lit 2097152) (ec81416_4995_1_2404 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4995_1_2812 i))) (ec81416_4995_1_2415 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)) (ec81416_4995_1_3091 D c i genericMarker))) (ec81416_4995_1_2436 i ec81416_4995_1_613 Bool.true (nat_lit 20971071) (ec81416_4995_1_2435 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2417 i)) (ec81416_4995_1_2897 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))) (ec81416_4995_1_2257 i (ec81416_4995_1_2259 i k) (ec81416_4995_1_2728 D c i genericMarker) (ec81416_4995_1_312 (ec81416_4995_1_2409 i k) (Nat.add ec81416_4995_1_1079 ec81416_4995_1_516) (ec81416_4995_1_2245 i) (ec81416_4995_1_2259 i k) ec81416_4995_1_432 ec81416_4995_1_588 (ec81416_4995_1_2806 i k) (ec81416_4995_1_2740 i k) (nat_lit 0) ((by decide +kernel)) Bool.false (ec81416_4995_1_2450 i k ec81416_4995_1_1079 ec81416_4995_1_516 Bool.false Bool.false (ec81416_4995_1_3149 i k) (ec81416_4995_1_2445 i k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_353 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2429 i k) k ec81416_4995_1_353 (ec81416_4995_1_2873 i k)) (ec81416_4995_1_2444 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) (Nat.add ec81416_4995_1_712 ec81416_4995_1_315) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_151 ec81416_4995_1_52) (nat_lit 0) (ec81416_4995_1_2289 k ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)) (ec81416_4995_1_2315 k) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2303 k) ec81416_4995_1_712 ec81416_4995_1_315 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2303 k) ec81416_4995_1_153 k ec81416_4995_1_197 ec81416_4995_1_355 (ec81416_4995_1_2289 k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec81416_4995_1_2478 k)) (ec81416_4995_1_2296 k ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)) a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2303 k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_215 (ec81416_4995_1_2315 k) (ec81416_4995_1_2296 k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec81416_4995_1_2478 k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2597 i k) (ec81416_4995_1_2320 i k) (ec81416_4995_1_2321 i k) ec81416_4995_1_604 ec81416_4995_1_545 (ec81416_4995_1_2612 i k (ec81416_4995_1_2276 i k) ec81416_4995_1_454 (nat_lit 20) (ec81416_4995_1_2588 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k))) (ec81416_4995_1_2591 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)) (ec81416_4995_1_2376 i k))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2424 i k) ec81416_4995_1_303 Bool.true (nat_lit 350488137400481480703) (ec81416_4995_1_2441 i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2424 i k)) (ec81416_4995_1_2775 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

private theorem ec81416_4995_1_3361 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2353 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2353 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2353 i k)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) (ec81416_4995_1_3360 D c i genericMarker k a))

private theorem ec81416_4995_1_3733 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_741) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2219 D c

private theorem ec81416_4995_1_3737 :
    ∀ (i : Nat) (k : Real), (@LE.le Real Real.instLE (ec81416_4995_1_2321 i k) (ec81416_4995_1_2300 i) → False) → @LT.lt Real Real.instLT (ec81416_4995_1_2300 i) (ec81416_4995_1_2321 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2461 i k

private theorem ec81416_4995_1_3765 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4995_1_174 D)) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2218 D c

private theorem ec81416_4995_1_3770 :
    ∀ (D i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2939 D i k

private theorem ec81416_4995_1_3776 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_32 (ec81416_4995_1_2361 i) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3263 D i k

private theorem ec81416_4995_1_3780 :
    ∀ (D i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) (Nat.add k_1 l) Bool.false :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2940 D i k

private theorem ec81416_4995_1_3781 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_732 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2927 D i k

private theorem ec81416_4995_1_3784 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2936 D i k

private theorem ec81416_4995_1_3787 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_332 (ec81416_4995_1_2751 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3223 D i k

private theorem ec81416_4995_1_3790 :
    ∀ (D i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2932 D i k

private theorem ec81416_4995_1_3799 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_652 (ec81416_4995_1_2835 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3169 D i k

private theorem ec81416_4995_1_3809 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_732 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2930 D i k

private theorem ec81416_4995_1_3821 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_679 (ec81416_4995_1_2888 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3154 D i k

private theorem ec81416_4995_1_3822 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2926 D i k

private theorem ec81416_4995_1_3826 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_109 (ec81416_4995_1_2617 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3251 D i k

private theorem ec81416_4995_1_3827 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_225 (ec81416_4995_1_2699 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3242 D i k

private theorem ec81416_4995_1_3829 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_542 (ec81416_4995_1_2808 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3194 D i k

private theorem ec81416_4995_1_3830 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_498 (ec81416_4995_1_2779 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3206 D i k

private theorem ec81416_4995_1_3848 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_460 (ec81416_4995_1_2724 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3190 D c i k

private theorem ec81416_4995_1_3851 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3240 D c i k

private theorem ec81416_4995_1_3853 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2841 D c i k

private theorem ec81416_4995_1_3862 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2842 D c i k

private theorem ec81416_4995_1_3863 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) ec81416_4995_1_763 ec81416_4995_1_979 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_763) (Nat.mul n ec81416_4995_1_979) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2864 D c i k

private theorem ec81416_4995_1_3879 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2844 D c i k

private theorem ec81416_4995_1_3880 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_128 (ec81416_4995_1_2413 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3217 D c i k

private theorem ec81416_4995_1_3883 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2839 D c i k

private theorem ec81416_4995_1_3887 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) (ec81416_4995_1_2230 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 ec81416_4995_1_659) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3156 D c i k

private theorem ec81416_4995_1_3888 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2849 D c i k

private theorem ec81416_4995_1_3890 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2756 D c i genericMarker

private theorem ec81416_4995_1_3891 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_659 (ec81416_4995_1_2770 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3159 D c i k

private theorem ec81416_4995_1_3894 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_734 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2832 D c i k

private theorem ec81416_4995_1_3912 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) ec81416_4995_1_153 ec81416_4995_1_778 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_778) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2863 D c i k

private theorem ec81416_4995_1_3916 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) ec81416_4995_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 ec81416_4995_1_460) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3189 D c i k

private theorem ec81416_4995_1_3918 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 ec81416_4995_1_715) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3145 D c i k

private theorem ec81416_4995_1_3919 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_203 (ec81416_4995_1_2671 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3208 D c i k

private theorem ec81416_4995_1_3929 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2755 D c i genericMarker

private theorem ec81416_4995_1_3930 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_299 (ec81416_4995_1_2688 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3201 D c i k

private theorem ec81416_4995_1_3935 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2840 D c i k

private theorem ec81416_4995_1_3938 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2846 D c i k

private theorem ec81416_4995_1_3940 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2789 D c i genericMarker

private theorem ec81416_4995_1_3955 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2353 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2353 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3361 D c i genericMarker k a

private theorem ec81416_4995_1_3991 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_732 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3809 D i k

private theorem ec81416_4995_1_3992 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_32 (ec81416_4995_1_2361 i) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3776 D i k

private theorem ec81416_4995_1_4000 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_652 (ec81416_4995_1_2835 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3799 D i k

private theorem ec81416_4995_1_4001 :
    ∀ (D i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) (Nat.add k_1 l) Bool.false :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3780 D i k

private theorem ec81416_4995_1_4002 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_542 (ec81416_4995_1_2808 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3829 D i k

private theorem ec81416_4995_1_4005 :
    ∀ (D i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3770 D i k

private theorem ec81416_4995_1_4006 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_109 (ec81416_4995_1_2617 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3826 D i k

private theorem ec81416_4995_1_4008 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3822 D i k

private theorem ec81416_4995_1_4010 :
    ∀ (D i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2925 D i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3790 D i k

private theorem ec81416_4995_1_4014 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2925 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3784 D i k

private theorem ec81416_4995_1_4016 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_732 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3781 D i k

private theorem ec81416_4995_1_4017 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_332 (ec81416_4995_1_2751 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3787 D i k

private theorem ec81416_4995_1_4020 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_225 (ec81416_4995_1_2699 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3827 D i k

private theorem ec81416_4995_1_4022 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_679 (ec81416_4995_1_2888 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3821 D i k

private theorem ec81416_4995_1_4023 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) ec81416_4995_1_498 (ec81416_4995_1_2779 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3830 D i k

private theorem ec81416_4995_1_4025 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3888 D c i k

private theorem ec81416_4995_1_4026 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) ec81416_4995_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 ec81416_4995_1_460) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3916 D c i k

private theorem ec81416_4995_1_4028 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3938 D c i k

private theorem ec81416_4995_1_4032 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3940 D c i genericMarker

private theorem ec81416_4995_1_4033 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3853 D c i k

private theorem ec81416_4995_1_4038 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3879 D c i k

private theorem ec81416_4995_1_4039 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3929 D c i genericMarker

private theorem ec81416_4995_1_4044 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_128 (ec81416_4995_1_2413 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3880 D c i k

private theorem ec81416_4995_1_4047 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_659 (ec81416_4995_1_2770 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3891 D c i k

private theorem ec81416_4995_1_4049 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3935 D c i k

private theorem ec81416_4995_1_4051 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_734 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3894 D c i k

private theorem ec81416_4995_1_4052 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) ec81416_4995_1_763 ec81416_4995_1_979 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_763) (Nat.mul n ec81416_4995_1_979) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3863 D c i k

private theorem ec81416_4995_1_4053 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3851 D c i k

private theorem ec81416_4995_1_4062 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_203 (ec81416_4995_1_2671 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3919 D c i k

private theorem ec81416_4995_1_4063 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) (ec81416_4995_1_2230 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 ec81416_4995_1_659) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3887 D c i k

private theorem ec81416_4995_1_4065 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_460 (ec81416_4995_1_2724 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3848 D c i k

private theorem ec81416_4995_1_4066 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 ec81416_4995_1_715) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3918 D c i k

private theorem ec81416_4995_1_4070 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) ec81416_4995_1_153 ec81416_4995_1_778 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_778) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3912 D c i k

private theorem ec81416_4995_1_4072 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65969774922240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65969774922240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65969774922240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_734 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3883 D c i k

private theorem ec81416_4995_1_4073 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2836 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2836 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3862 D c i k

private theorem ec81416_4995_1_4075 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3890 D c i genericMarker

private theorem ec81416_4995_1_4077 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) ec81416_4995_1_299 (ec81416_4995_1_2688 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3930 D c i k

private theorem ec81416_4995_1_4080 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_91 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2325 i k))) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ ec81416_4995_1_3962_q846 D c hc i genericMarker k a h

private theorem ec81416_4995_1_4082_q846_oai :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k) → @LT.lt Real Real.instLT (ec81416_4995_1_2300 i) (ec81416_4995_1_2321 i k) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k)) ↦ ec81416_4995_1_3737 i k (ec81416_4995_1_3954_q846 D c i genericMarker k a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 65969774922240) ec81416_4995_1_734 (ec81416_4995_1_2826 D c i k) (Nat.add ec81416_4995_1_2064 ec81416_4995_1_2157) (ec81416_4995_1_2328 i) (ec81416_4995_1_3984 i k) (Nat.add ec81416_4995_1_1099 ec81416_4995_1_1036) (ec81416_4995_1_755 ec81416_4995_1_51) (ec81416_4995_1_4033 D c i k (ec81416_4995_1_2299 i) ec81416_4995_1_815 ec81416_4995_1_1099 ec81416_4995_1_1036 (ec81416_4995_1_4066 D c i k) (ec81416_4995_1_4052 D c i k (nat_lit 8) (ec81416_4995_1_4026 D c i k))) (ec81416_4995_1_4051 D c i k ec81416_4995_1_51 (ec81416_4995_1_3984 i k) ec81416_4995_1_487 (ec81416_4995_1_4044 D c i k)) (nat_lit 79) ((by decide +kernel)) (ec81416_4995_1_4038 D c i k ec81416_4995_1_2064 ec81416_4995_1_2157 Bool.true Bool.true (ec81416_4995_1_4038 D c i k ec81416_4995_1_1701 ec81416_4995_1_1900 Bool.true Bool.true (ec81416_4995_1_4038 D c i k ec81416_4995_1_1455 ec81416_4995_1_875 Bool.true Bool.true (ec81416_4995_1_4028 D c i k ec81416_4995_1_1423 Bool.true (nat_lit 104863) (ec81416_4995_1_4073 D c i k ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_1023 ec81416_4995_1_821 (ec81416_4995_1_4025 D c i k ec81416_4995_1_763 ec81416_4995_1_982 (nat_lit 100) (ec81416_4995_1_4051 D c i k ec81416_4995_1_460 ec81416_4995_1_763 (ec81416_4995_1_2724 D i k) (ec81416_4995_1_3171 D c i k))) (ec81416_4995_1_4070 D c i k (nat_lit 70) (ec81416_4995_1_4053 D c i k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec81416_4995_1_4028 D c i k ec81416_4995_1_820 Bool.true (nat_lit 10994846793279) (ec81416_4995_1_4073 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_778 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_4030 D c i k)) (ec81416_4995_1_4053 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_4995_1_4038 D c i k ec81416_4995_1_1621 ec81416_4995_1_1387 Bool.true Bool.false (ec81416_4995_1_4028 D c i k ec81416_4995_1_1591 Bool.true (nat_lit 5242799) (ec81416_4995_1_4073 D c i k (ec81416_4995_1_3964 D c) (ec81416_4995_1_2299 i) ec81416_4995_1_1065 ec81416_4995_1_1099 (ec81416_4995_1_4051 D c i k ec81416_4995_1_659 (ec81416_4995_1_3964 D c) (ec81416_4995_1_2770 D i k) (ec81416_4995_1_3146 D c i k)) (ec81416_4995_1_4066 D c i k) (ec81416_4995_1_4039 D c i genericMarker))) (ec81416_4995_1_4028 D c i k ec81416_4995_1_1342 Bool.false (nat_lit 5497469009919) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_4030 D c i k) ec81416_4995_1_270 ec81416_4995_1_741 ec81416_4995_1_813 ec81416_4995_1_896 (ec81416_4995_1_4025 D c i k ec81416_4995_1_153 ec81416_4995_1_772 (nat_lit 2) (ec81416_4995_1_4051 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65969774922240)) (ec81416_4995_1_3233 D c i k))) (ec81416_4995_1_4072 D c i k ec81416_4995_1_203 ec81416_4995_1_741 (ec81416_4995_1_4011 D i k) (ec81416_4995_1_4077 D c i k)) ec81416_4995_1_969)))) (ec81416_4995_1_4038 D c i k ec81416_4995_1_1935 ec81416_4995_1_2112 Bool.false Bool.true (ec81416_4995_1_4038 D c i k ec81416_4995_1_1534 ec81416_4995_1_1561 Bool.false Bool.false (ec81416_4995_1_4028 D c i k ec81416_4995_1_1509 Bool.false (nat_lit 5242794) (ec81416_4995_1_4049 D c i k ec81416_4995_1_777 (ec81416_4995_1_3964 D c) ec81416_4995_1_941 ec81416_4995_1_1095 (ec81416_4995_1_4025 D c i k ec81416_4995_1_741 ec81416_4995_1_891 (nat_lit 1048576) (ec81416_4995_1_4051 D c i k ec81416_4995_1_203 ec81416_4995_1_741 (ec81416_4995_1_4011 D i k) (ec81416_4995_1_4077 D c i k))) (ec81416_4995_1_4063 D c i k) (ec81416_4995_1_3733 D c))) (ec81416_4995_1_4028 D c i k ec81416_4995_1_1526 Bool.false (nat_lit 4) (ec81416_4995_1_4049 D c i k (ec81416_4995_1_245 D) (ec81416_4995_1_3964 D c) ec81416_4995_1_972 ec81416_4995_1_1095 (ec81416_4995_1_4025 D c i k (ec81416_4995_1_174 D) ec81416_4995_1_925 (nat_lit 1048576) (ec81416_4995_1_4051 D c i k ec81416_4995_1_299 (ec81416_4995_1_174 D) (ec81416_4995_1_4009 D i k) (ec81416_4995_1_4065 D c i k))) (ec81416_4995_1_4063 D c i k) (ec81416_4995_1_3765 D c)))) (ec81416_4995_1_4038 D c i k ec81416_4995_1_1696 ec81416_4995_1_2033 Bool.true Bool.true (ec81416_4995_1_4028 D c i k ec81416_4995_1_1676 Bool.true (nat_lit 79) (ec81416_4995_1_4073 D c i k (ec81416_4995_1_3764 i k) (ec81416_4995_1_3760 i k) ec81416_4995_1_1077 ec81416_4995_1_1286 (ec81416_4995_1_4025 D c i k (ec81416_4995_1_3965 i k) ec81416_4995_1_1030 (nat_lit 65536) (ec81416_4995_1_4051 D c i k ec81416_4995_1_593 (ec81416_4995_1_3965 i k) (ec81416_4995_1_4003 D i k) (ec81416_4995_1_4047 D c i k))) (ec81416_4995_1_4033 D c i k (ec81416_4995_1_3984 i k) ec81416_4995_1_292 ec81416_4995_1_804 ec81416_4995_1_796 (ec81416_4995_1_4072 D c i k ec81416_4995_1_51 (ec81416_4995_1_3984 i k) ec81416_4995_1_487 (ec81416_4995_1_4044 D c i k)) (ec81416_4995_1_4070 D c i k (nat_lit 1048576) (ec81416_4995_1_4053 D c i k))) (ec81416_4995_1_3955 D c i genericMarker k a))) (ec81416_4995_1_4038 D c i k ec81416_4995_1_1738 ec81416_4995_1_1773 Bool.false Bool.true (ec81416_4995_1_4028 D c i k ec81416_4995_1_1721 Bool.false (nat_lit 5242879) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_4030 D c i k) (ec81416_4995_1_4007 D i k) (ec81416_4995_1_3994 D i k) ec81416_4995_1_866 ec81416_4995_1_1486 (ec81416_4995_1_4051 D c i k ec81416_4995_1_128 (ec81416_4995_1_4007 D i k) (ec81416_4995_1_3971 i k) (ec81416_4995_1_4062 D c i k)) (ec81416_4995_1_4033 D c i k (ec81416_4995_1_174 D) (ec81416_4995_1_3965 i k) ec81416_4995_1_927 ec81416_4995_1_1022 (ec81416_4995_1_4072 D c i k ec81416_4995_1_299 (ec81416_4995_1_174 D) (ec81416_4995_1_4009 D i k) (ec81416_4995_1_4065 D c i k)) (ec81416_4995_1_4072 D c i k ec81416_4995_1_593 (ec81416_4995_1_3965 i k) (ec81416_4995_1_4003 D i k) (ec81416_4995_1_4047 D c i k))) (ec81416_4995_1_4080 D c hc i genericMarker k a h))) (ec81416_4995_1_4028 D c i k ec81416_4995_1_1760 Bool.true (nat_lit 5242879) (ec81416_4995_1_4073 D c i k (ec81416_4995_1_2299 i) (ec81416_4995_1_4015 D i k ec81416_4995_1_814) ec81416_4995_1_1128 ec81416_4995_1_1435 (ec81416_4995_1_4051 D c i k ec81416_4995_1_715 (ec81416_4995_1_2299 i) (ec81416_4995_1_2799 D c i k) (ec81416_4995_1_2837 D c i k)) (ec81416_4995_1_4033 D c i k (ec81416_4995_1_4007 D i k) ec81416_4995_1_814 ec81416_4995_1_849 ec81416_4995_1_1012 (ec81416_4995_1_4072 D c i k ec81416_4995_1_128 (ec81416_4995_1_4007 D i k) (ec81416_4995_1_3971 i k) (ec81416_4995_1_4062 D c i k)) (ec81416_4995_1_4052 D c i k (nat_lit 2) (ec81416_4995_1_4026 D c i k))) (ec81416_4995_1_146 (nat_lit 2) (ec81416_4995_1_2272 i) (ec81416_4995_1_4018 D i k) (ec81416_4995_1_4075 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 96) ec81416_4995_1_732 (ec81416_4995_1_2920 D i k) (Nat.add ec81416_4995_1_2098 ec81416_4995_1_2081) (ec81416_4995_1_2272 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec81416_4995_1_4018 D i k)) (ec81416_4995_1_759 ec81416_4995_1_498) (Nat.mul (nat_lit 4) ec81416_4995_1_884) (ec81416_4995_1_4016 D i k ec81416_4995_1_498 (ec81416_4995_1_2272 i) (ec81416_4995_1_4019 D i k) (ec81416_4995_1_4002 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_3995 D i k) (ec81416_4995_1_4018 D i k) ec81416_4995_1_884 (nat_lit 4) (ec81416_4995_1_3991 D i k ec81416_4995_1_225 (ec81416_4995_1_4018 D i k) (ec81416_4995_1_3999 D i k) (ec81416_4995_1_4017 D i k))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_4010 D i k ec81416_4995_1_2098 ec81416_4995_1_2081 Bool.false Bool.true (ec81416_4995_1_4010 D i k ec81416_4995_1_1854 ec81416_4995_1_1944 Bool.false Bool.false (ec81416_4995_1_4010 D i k ec81416_4995_1_1385 ec81416_4995_1_1489 Bool.false Bool.false (ec81416_4995_1_4005 D i k ec81416_4995_1_1343 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_3995 D i k) (ec81416_4995_1_3997 D i k) (ec81416_4995_1_4018 D i k) ec81416_4995_1_812 ec81416_4995_1_905 (ec81416_4995_1_3991 D i k ec81416_4995_1_32 (ec81416_4995_1_3997 D i k) (ec81416_4995_1_2361 i) (ec81416_4995_1_4006 D i k)) (ec81416_4995_1_4016 D i k ec81416_4995_1_225 (ec81416_4995_1_4018 D i k) (ec81416_4995_1_3999 D i k) (ec81416_4995_1_4017 D i k)) (ec81416_4995_1_2377 D i k))) (ec81416_4995_1_4005 D i k ec81416_4995_1_1456 Bool.false (nat_lit 1) (ec81416_4995_1_4001 D i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_762 ec81416_4995_1_1151 (ec81416_4995_1_3991 D i k (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96)) (ec81416_4995_1_3992 D i k)) (ec81416_4995_1_4014 D i k (ec81416_4995_1_2302 i) ec81416_4995_1_1110 (nat_lit 2) (ec81416_4995_1_4016 D i k ec81416_4995_1_679 (ec81416_4995_1_2302 i) (ec81416_4995_1_4021 D i k) (ec81416_4995_1_4008 D i k))) (ec81416_4995_1_2651 i)))) (ec81416_4995_1_4010 D i k ec81416_4995_1_1496 ec81416_4995_1_1617 Bool.false Bool.false (ec81416_4995_1_4001 D i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_1038 ec81416_4995_1_998 (ec81416_4995_1_3991 D i k ec81416_4995_1_542 (ec81416_4995_1_2265 i) (ec81416_4995_1_3998 D i k) (ec81416_4995_1_4000 D i k)) (ec81416_4995_1_4014 D i k (ec81416_4995_1_2279 i) ec81416_4995_1_957 (nat_lit 2) (ec81416_4995_1_4016 D i k ec81416_4995_1_332 (ec81416_4995_1_2279 i) (ec81416_4995_1_4004 D i k) (ec81416_4995_1_4023 D i k))) (ec81416_4995_1_2629 i)) (ec81416_4995_1_4005 D i k ec81416_4995_1_1588 Bool.false (nat_lit 3) (ec81416_4995_1_4001 D i k (ec81416_4995_1_2302 i) (ec81416_4995_1_2307 i) ec81416_4995_1_1122 ec81416_4995_1_1059 (ec81416_4995_1_3991 D i k ec81416_4995_1_679 (ec81416_4995_1_2302 i) (ec81416_4995_1_4021 D i k) (ec81416_4995_1_4008 D i k)) (ec81416_4995_1_4016 D i k ec81416_4995_1_652 (ec81416_4995_1_2307 i) (ec81416_4995_1_4012 D i k) (ec81416_4995_1_4022 D i k)) (ec81416_4995_1_2410 i))))) (ec81416_4995_1_4010 D i k ec81416_4995_1_1877 ec81416_4995_1_1827 Bool.false Bool.true (ec81416_4995_1_4010 D i k ec81416_4995_1_1434 ec81416_4995_1_1490 Bool.false Bool.false (ec81416_4995_1_4005 D i k ec81416_4995_1_1396 Bool.false (nat_lit 1) (ec81416_4995_1_4001 D i k (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) ec81416_4995_1_944 ec81416_4995_1_843 (ec81416_4995_1_3991 D i k ec81416_4995_1_332 (ec81416_4995_1_2279 i) (ec81416_4995_1_4004 D i k) (ec81416_4995_1_4023 D i k)) (ec81416_4995_1_4016 D i k ec81416_4995_1_109 (ec81416_4995_1_2297 i) (ec81416_4995_1_3993 D i k) (ec81416_4995_1_4020 D i k)) (ec81416_4995_1_2393 i))) (ec81416_4995_1_4001 D i k (ec81416_4995_1_2272 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1000 ec81416_4995_1_1044 (ec81416_4995_1_3991 D i k ec81416_4995_1_498 (ec81416_4995_1_2272 i) (ec81416_4995_1_4019 D i k) (ec81416_4995_1_4002 D i k)) (ec81416_4995_1_4016 D i k ec81416_4995_1_542 (ec81416_4995_1_2265 i) (ec81416_4995_1_3998 D i k) (ec81416_4995_1_4000 D i k)) (ec81416_4995_1_4032 D c i genericMarker))) (ec81416_4995_1_4010 D i k ec81416_4995_1_1329 ec81416_4995_1_1473 Bool.false Bool.true (ec81416_4995_1_4005 D i k ec81416_4995_1_1287 Bool.false (nat_lit 1) (ec81416_4995_1_4001 D i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) ec81416_4995_1_842 ec81416_4995_1_770 (ec81416_4995_1_3991 D i k ec81416_4995_1_109 (ec81416_4995_1_2297 i) (ec81416_4995_1_3993 D i k) (ec81416_4995_1_4020 D i k)) (ec81416_4995_1_4016 D i k (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96)) (ec81416_4995_1_3992 D i k)) (ec81416_4995_1_2821 i))) (ec81416_4995_1_4005 D i k ec81416_4995_1_1437 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_3995 D i k) (ec81416_4995_1_2307 i) (ec81416_4995_1_3997 D i k) ec81416_4995_1_1089 ec81416_4995_1_816 (ec81416_4995_1_3991 D i k ec81416_4995_1_652 (ec81416_4995_1_2307 i) (ec81416_4995_1_4012 D i k) (ec81416_4995_1_4022 D i k)) (ec81416_4995_1_4016 D i k ec81416_4995_1_32 (ec81416_4995_1_3997 D i k) (ec81416_4995_1_2361 i) (ec81416_4995_1_4006 D i k)) (ec81416_4995_1_2294 i (ec81416_4995_1_3804 D i k) (ec81416_4995_1_3042 D c i genericMarker) h_1))))))))))))))))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4082_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4082_q846_oai
