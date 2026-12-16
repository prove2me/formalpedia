-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4085_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:20:18.929623+00:00
-- url     : https://prove2.me/submissions/ca83f790-83f7-4ae9-81e4-758a431b749e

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
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_f5.hex_b3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_3962_q846
import Theorems.hex_cc.hex_a0.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_4082_q846
import Theorems.hex_e0.hex_3a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_4083_q846
import Theorems.hex_c4.hex_1c.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_4084_q846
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

private theorem ec81416_4995_1_154 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec81416_4995_1_146 (nat_lit 1)

private theorem ec81416_4995_1_155 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec81416_4995_1_146 (nat_lit 0)

private theorem ec81416_4995_1_159 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec81416_4995_1_116 (nat_lit 64)

private theorem ec81416_4995_1_172 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec81416_4995_1_116 (nat_lit 0)

private theorem ec81416_4995_1_173 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec81416_4995_1_116 (nat_lit 8)

private theorem ec81416_4995_1_200 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s ec81416_4995_1_105 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_204 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec81416_4995_1_105 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_205 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_214 :
    ∀ (y : Real), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 y)) (And (@LE.le Real Real.instLE y (@Max.max Real Real.instMax ec81416_4995_1_177 y)) (And (@LE.le Real Real.instLE ec81416_4995_1_177 y → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 y) y) (@LE.le Real Real.instLE y ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 y) ec81416_4995_1_177))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules ec81416_4995_1_177

private theorem ec81416_4995_1_216 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_221 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_296 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s ec81416_4995_1_218 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_302 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_232) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5497512525864) ec81416_4995_1_232

private theorem ec81416_4995_1_308 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_312 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec81416_4995_1_218 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_336 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_337 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec81416_4995_1_218 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_350 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_354 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_232) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5497512525864) ec81416_4995_1_232

private theorem ec81416_4995_1_362 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_232) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5497512525864) ec81416_4995_1_232 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5497512525864) ec81416_4995_1_232

private theorem ec81416_4995_1_365 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_366 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s ec81416_4995_1_208 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_368 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_379 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 108) ec81416_4995_1_208 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_383 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_232) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5497512525864) ec81416_4995_1_232

private theorem ec81416_4995_1_384 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_232), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 s ec81416_4995_1_232 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5497512525864) ec81416_4995_1_232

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

private theorem ec81416_4995_1_1165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 d t :=
  ec81416_4995_1_350 ec81416_4995_1_967

private theorem ec81416_4995_1_1167 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  ec81416_4995_1_308 ec81416_4995_1_967

private theorem ec81416_4995_1_1168 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 ec81416_4995_1_208 ec81416_4995_1_967 :=
  ec81416_4995_1_366 ec81416_4995_1_967

private theorem ec81416_4995_1_1169 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208 d) :=
  ec81416_4995_1_381 ec81416_4995_1_967

private theorem ec81416_4995_1_1180 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1166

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

private theorem ec81416_4995_1_1415 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 ec81416_4995_1_208 ec81416_4995_1_1298 :=
  ec81416_4995_1_366 ec81416_4995_1_1298

private theorem ec81416_4995_1_1418 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 d t :=
  ec81416_4995_1_350 ec81416_4995_1_1298

private theorem ec81416_4995_1_1420 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208 d) :=
  ec81416_4995_1_381 ec81416_4995_1_1298

private theorem ec81416_4995_1_1421 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  ec81416_4995_1_308 ec81416_4995_1_1298

private theorem ec81416_4995_1_1432 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1419

private theorem ec81416_4995_1_1433 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1419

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

private theorem ec81416_4995_1_1813 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 ec81416_4995_1_129 ec81416_4995_1_756 :=
  ec81416_4995_1_1165 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_756 ec81416_4995_1_1168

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

private theorem ec81416_4995_1_1979 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 ec81416_4995_1_129 ec81416_4995_1_1125 :=
  ec81416_4995_1_1418 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_1125 ec81416_4995_1_1415

private theorem ec81416_4995_1_1996 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 ec81416_4995_1_68 ec81416_4995_1_418 :=
  ec81416_4995_1_1165 ec81416_4995_1_68 ec81416_4995_1_90 ec81416_4995_1_418 ec81416_4995_1_1813

private theorem ec81416_4995_1_2037 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_56 ec81416_4995_1_429 :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)

private theorem ec81416_4995_1_2087 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_50 c))) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ (ec81416_4995_1_1269 D c (ec81416_4995_1_50 c) (ec81416_4995_1_1261 D c (ec81416_4995_1_148 c) (ec81416_4995_1_246 D) (ec81416_4995_1_1915 D c))).2

private theorem ec81416_4995_1_2093 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4995_1_174 D)) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ (ec81416_4995_1_1269 D c (ec81416_4995_1_174 D) (ec81416_4995_1_1254 D c (ec81416_4995_1_148 c) (ec81416_4995_1_246 D) (ec81416_4995_1_1915 D c))).1

private theorem ec81416_4995_1_2094 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 ec81416_4995_1_68 ec81416_4995_1_418 :=
  ec81416_4995_1_1418 ec81416_4995_1_68 ec81416_4995_1_763 ec81416_4995_1_418 ec81416_4995_1_1979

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

private theorem ec81416_4995_1_2215 :
    @LT.lt Real Real.instLT ec81416_4995_1_301 ec81416_4995_1_170 :=
  ec81416_4995_1_379 ec81416_4995_1_967 (Nat.add ec81416_4995_1_904 ec81416_4995_1_916) ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_480 ec81416_4995_1_569 (ec81416_4995_1_1180 ec81416_4995_1_153 ec81416_4995_1_311 (nat_lit 7) (ec81416_4995_1_1167 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_1996)) (ec81416_4995_1_1180 ec81416_4995_1_90 ec81416_4995_1_506 (nat_lit 10) (ec81416_4995_1_1167 ec81416_4995_1_68 ec81416_4995_1_90 ec81416_4995_1_418 ec81416_4995_1_1813)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_4995_1_1166 ec81416_4995_1_904 ec81416_4995_1_916 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1166 ec81416_4995_1_164 ec81416_4995_1_288 ec81416_4995_1_655 ec81416_4995_1_500 (ec81416_4995_1_1180 ec81416_4995_1_93 ec81416_4995_1_582 (nat_lit 10) (ec81416_4995_1_1167 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_756 ec81416_4995_1_1168)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1166 ec81416_4995_1_153 ec81416_4995_1_387 (nat_lit 7) (ec81416_4995_1_1169 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_1996)) (ec81416_4995_1_379 ec81416_4995_1_1298 (Nat.add ec81416_4995_1_867 ec81416_4995_1_920) ec81416_4995_1_164 ec81416_4995_1_288 (Nat.mul (nat_lit 10) ec81416_4995_1_589) ec81416_4995_1_480 (ec81416_4995_1_1432 ec81416_4995_1_93 ec81416_4995_1_589 (nat_lit 10) (ec81416_4995_1_1420 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_1125 ec81416_4995_1_1415)) (ec81416_4995_1_1433 ec81416_4995_1_153 ec81416_4995_1_311 (nat_lit 7) (ec81416_4995_1_1421 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_2094)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_4995_1_1419 ec81416_4995_1_867 ec81416_4995_1_920 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1419 ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_569 ec81416_4995_1_500 (ec81416_4995_1_1433 ec81416_4995_1_763 ec81416_4995_1_506 (nat_lit 10) (ec81416_4995_1_1421 ec81416_4995_1_68 ec81416_4995_1_763 ec81416_4995_1_418 ec81416_4995_1_1979)) (ec81416_4995_1_1432 ec81416_4995_1_153 ec81416_4995_1_387 (nat_lit 7) (ec81416_4995_1_1420 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_2094)) ec81416_4995_1_2203) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_4995_1_1419 ec81416_4995_1_838 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec81416_4995_1_1419 ec81416_4995_1_93 ec81416_4995_1_763 ec81416_4995_1_582 ec81416_4995_1_442 (ec81416_4995_1_1421 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_1125 ec81416_4995_1_1415) (ec81416_4995_1_1420 ec81416_4995_1_68 ec81416_4995_1_763 ec81416_4995_1_418 ec81416_4995_1_1979) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_4995_1_1166 ec81416_4995_1_855 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec81416_4995_1_1166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_93) ec81416_4995_1_90 ec81416_4995_1_589 ec81416_4995_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec81416_4995_1_1166 ec81416_4995_1_93 ec81416_4995_1_589 (ec81416_4995_1_1169 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_756 ec81416_4995_1_1168)) (ec81416_4995_1_1169 ec81416_4995_1_68 ec81416_4995_1_90 ec81416_4995_1_418 ec81416_4995_1_1813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)))))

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

private theorem ec81416_4995_1_2221 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_50 c))) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2087 D c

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

private theorem ec81416_4995_1_2238 :
    ∀ (c k : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LE.le Real Real.instLE k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k))))))))))))) :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false c k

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

private theorem ec81416_4995_1_2263 :
    ∀ (i : Nat), @Eq Real (Real.sqrt (ec81416_4995_1_2242 i)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2242 i)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sqrt_rule (ec81416_4995_1_2242 i)

private theorem ec81416_4995_1_2264 :
    ∀ (i : Nat), @LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2254 i).1

private theorem ec81416_4995_1_2271 :
    ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero k :=
  fun (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 k OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule a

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

private theorem ec81416_4995_1_2293 :
    ∀ (i : Nat) (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) → @LE.le Real Real.instLE (ec81416_4995_1_2272 i) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i)

private theorem ec81416_4995_1_2294 :
    ∀ (i : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2278 i)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2278 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2278 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  fun (i : Nat) ↦ ec81416_4995_1_155 (ec81416_4995_1_2278 i)

private theorem ec81416_4995_1_2296 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_127 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)

private theorem ec81416_4995_1_2304 :
    ∀ (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) k ec81416_4995_1_96)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_4995_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k)) :=
  fun (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false k ec81416_4995_1_96 ((by decide +kernel))).2.2.1

private theorem ec81416_4995_1_2305 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2287 i).2

private theorem ec81416_4995_1_2315 :
    ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2303 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2303 k)

private theorem ec81416_4995_1_2318 :
    ∀ (c : Real) (i : Nat) (k : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i)) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i)

private theorem ec81416_4995_1_2332 :
    ∀ (i : Nat) (k y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2321 i k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2321 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2321 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_173 (ec81416_4995_1_2321 i k)

private theorem ec81416_4995_1_2344 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (ec81416_4995_1_2265 i)) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_4995_1_1063 (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_4995_1_1076

private theorem ec81416_4995_1_2355 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ (ec81416_4995_1_2238 c k).1 hc (ec81416_4995_1_2271 k a)

private theorem ec81416_4995_1_2362 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k)

private theorem ec81416_4995_1_2368 :
    ∀ (D i : Nat) (k : Real), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast D) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2286 i k)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2286 i k) → @LE.le Real Real.instLE (ec81416_4995_1_2286 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast D) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (D i : Nat) (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec81416_4995_1_2286 i k) D).2.2

private theorem ec81416_4995_1_2370 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_104 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k)

private theorem ec81416_4995_1_2371 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_104 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k)

private theorem ec81416_4995_1_2372 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (ec81416_4995_1_2281 i)) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_4995_1_1063 (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_4995_1_1076

private theorem ec81416_4995_1_2376 :
    ∀ (i : Nat) (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2259 i k) ec81416_4995_1_144)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_4995_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2259 i k))) :=
  fun (i : Nat) (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec81416_4995_1_2259 i k) ec81416_4995_1_144 ((by decide +kernel))).2.2.1

private theorem ec81416_4995_1_2377 :
    ∀ (D i : Nat) (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast D) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2286 i k))) :=
  fun (D i : Nat) (k : Real) ↦ (ec81416_4995_1_2368 D i k).1

private theorem ec81416_4995_1_2382 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2363 i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2363 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2363 i k)

private theorem ec81416_4995_1_2384 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2363 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2363 i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) (Nat.add k_1 l) Bool.true :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2363 i k)

private theorem ec81416_4995_1_2385 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2357 k) ec81416_4995_1_105 (ec81416_4995_1_2357 k) :=
  fun (k : Real) ↦ ec81416_4995_1_200 (ec81416_4995_1_2357 k)

private theorem ec81416_4995_1_2387 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2357 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2357 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  fun (k : Real) ↦ ec81416_4995_1_205 (ec81416_4995_1_2357 k)

private theorem ec81416_4995_1_2389 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2357 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2357 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  fun (k : Real) ↦ ec81416_4995_1_221 (ec81416_4995_1_2357 k)

private theorem ec81416_4995_1_2393 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2284 i).2.1 (ec81416_4995_1_2248 i)

private theorem ec81416_4995_1_2394 :
    ∀ (i : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2287 i).1 (ec81416_4995_1_2264 i)

private theorem ec81416_4995_1_2401 :
    ∀ (D i : Nat) (k : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2236 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2236 k)) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2236 k)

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

private theorem ec81416_4995_1_2453 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_188 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)

private theorem ec81416_4995_1_2455 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2253 i) (ec81416_4995_1_2278 i) (ec81416_4995_1_2263 i)

private theorem ec81416_4995_1_2456 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_221 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2459 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) ec81416_4995_1_105 (ec81416_4995_1_2448 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_200 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2462 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)

private theorem ec81416_4995_1_2463 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)

private theorem ec81416_4995_1_2464 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_205 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2465 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_188 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)

private theorem ec81416_4995_1_2467 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) ec81416_4995_1_232 (ec81416_4995_1_2458 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_384 (ec81416_4995_1_2458 i)

private theorem ec81416_4995_1_2469 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) d t :=
  fun (i : Nat) ↦ ec81416_4995_1_302 (ec81416_4995_1_2460 i)

private theorem ec81416_4995_1_2471 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) d t :=
  fun (i : Nat) ↦ ec81416_4995_1_302 (ec81416_4995_1_2458 i)

private theorem ec81416_4995_1_2478 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) ec81416_4995_1_52 ec81416_4995_1_447 :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)

private theorem ec81416_4995_1_2479 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_232 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_354 (ec81416_4995_1_2460 i)

private theorem ec81416_4995_1_2481 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_232 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_383 (ec81416_4995_1_2460 i)

private theorem ec81416_4995_1_2483 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_232 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_354 (ec81416_4995_1_2458 i)

private theorem ec81416_4995_1_2484 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_232 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_383 (ec81416_4995_1_2458 i)

private theorem ec81416_4995_1_2485 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) ec81416_4995_1_232 (ec81416_4995_1_2460 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_384 (ec81416_4995_1_2460 i)

private theorem ec81416_4995_1_2486 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i) ec81416_4995_1_105 (ec81416_4995_1_2480 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_200 (ec81416_4995_1_2480 i)

private theorem ec81416_4995_1_2488 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_221 (ec81416_4995_1_2480 i)

private theorem ec81416_4995_1_2489 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2466 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2466 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2466 i)

private theorem ec81416_4995_1_2490 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2476 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2476 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2476 i)

private theorem ec81416_4995_1_2491 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_205 (ec81416_4995_1_2480 i)

private theorem ec81416_4995_1_2492 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i) ec81416_4995_1_194 (ec81416_4995_1_2443 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i)

private theorem ec81416_4995_1_2497 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961786114068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961786114068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961786114068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i)

private theorem ec81416_4995_1_2499 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961786114068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961786114068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961786114068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_194 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i)

private theorem ec81416_4995_1_2501 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961786114068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961786114068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961786114068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_194 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i)

private theorem ec81416_4995_1_2502 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2476 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2476 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2476 i)

private theorem ec81416_4995_1_2503 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2466 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2466 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2466 i)

private theorem ec81416_4995_1_2506 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2500 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2500 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2500 i)

private theorem ec81416_4995_1_2507 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2500 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2500 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2500 i)

private theorem ec81416_4995_1_2508 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2500 i)

private theorem ec81416_4995_1_2509 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2500 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2500 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2500 i)

private theorem ec81416_4995_1_2510 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k)) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ (ec81416_4995_1_2238 c k).2.2.2.2.2.2.2.2.2.2.1 (ec81416_4995_1_2355 c hc k a)

private theorem ec81416_4995_1_2513 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_187 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i)

private theorem ec81416_4995_1_2514 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_187 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i)

private theorem ec81416_4995_1_2517 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) ec81416_4995_1_187 (ec81416_4995_1_2482 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i)

private theorem ec81416_4995_1_2519 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051688) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i)

private theorem ec81416_4995_1_2520 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2223 c k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2223 c k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2223 c k)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2223 c k) (ec81416_4995_1_2355 c hc k a))

private theorem ec81416_4995_1_2521 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_190 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i)

private theorem ec81416_4995_1_2522 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_199 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k)

private theorem ec81416_4995_1_2523 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2500 i) ec81416_4995_1_153 ec81416_4995_1_359 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2500 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_359) :=
  fun (i : Nat) ↦ ec81416_4995_1_2507 i ec81416_4995_1_153 ec81416_4995_1_359

private theorem ec81416_4995_1_2524 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831888) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_343 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)

private theorem ec81416_4995_1_2525 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2511 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2511 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2511 i)

private theorem ec81416_4995_1_2526 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_368 (ec81416_4995_1_2518 c i k)

private theorem ec81416_4995_1_2527 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831888) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_343 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)

private theorem ec81416_4995_1_2528 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_296 (ec81416_4995_1_2518 c i k)

private theorem ec81416_4995_1_2530 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) d t :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_336 (ec81416_4995_1_2518 c i k)

private theorem ec81416_4995_1_2533 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i)

private theorem ec81416_4995_1_2535 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831888) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)

private theorem ec81416_4995_1_2537 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k)

private theorem ec81416_4995_1_2541 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2511 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2511 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2511 i)

private theorem ec81416_4995_1_2543 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_199 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k)

private theorem ec81416_4995_1_2544 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_365 (ec81416_4995_1_2518 c i k)

private theorem ec81416_4995_1_2549 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k)

private theorem ec81416_4995_1_2550 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10995025051708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10995025051708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10995025051708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_190 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i)

private theorem ec81416_4995_1_2551 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)

private theorem ec81416_4995_1_2552 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) ec81416_4995_1_190 (ec81416_4995_1_2498 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i)

private theorem ec81416_4995_1_2554 :
    ∀ (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2529 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2529 c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) (Nat.add k_1 l) Bool.false :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2529 c i k)

private theorem ec81416_4995_1_2556 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2547 i k)

private theorem ec81416_4995_1_2558 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2548 i k)

private theorem ec81416_4995_1_2559 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2547 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2547 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2547 i k)

private theorem ec81416_4995_1_2560 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2529 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2529 c i k)

private theorem ec81416_4995_1_2563 :
    ∀ (i : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2278 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2278 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2278 i)).2.1 (ec81416_4995_1_2394 i)

private theorem ec81416_4995_1_2565 :
    ∀ (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2547 i k)

private theorem ec81416_4995_1_2566 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2529 c i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2529 c i k)

private theorem ec81416_4995_1_2567 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2531 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2531 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2531 i)

private theorem ec81416_4995_1_2568 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2548 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2548 i k)

private theorem ec81416_4995_1_2571 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2547 i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2547 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2547 i k)

private theorem ec81416_4995_1_2573 :
    ∀ (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2529 c i k)

private theorem ec81416_4995_1_2574 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2531 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2531 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2531 i)

private theorem ec81416_4995_1_2575 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2531 i)

private theorem ec81416_4995_1_2580 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i)

private theorem ec81416_4995_1_2581 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_224 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i)

private theorem ec81416_4995_1_2582 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_224 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i)

private theorem ec81416_4995_1_2583 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) ec81416_4995_1_224 (ec81416_4995_1_2512 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i)

private theorem ec81416_4995_1_2585 :
    ∀ (i : Nat) (k y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2548 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2548 i k) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2548 i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec81416_4995_1_2587 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2578 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2578 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2578 i)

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

private theorem ec81416_4995_1_2598 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2578 i)

private theorem ec81416_4995_1_2599 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2578 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2578 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2578 i)

private theorem ec81416_4995_1_2604 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_120 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)

private theorem ec81416_4995_1_2605 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2606 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2609 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_120 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)

private theorem ec81416_4995_1_2610 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)

private theorem ec81416_4995_1_2612 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2597 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2597 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2597 i k)

private theorem ec81416_4995_1_2615 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_226 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2616 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_226 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2618 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_198 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2619 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748778545172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748778545172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_209 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)

private theorem ec81416_4995_1_2622 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_198 (ec81416_4995_1_2579 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2624 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) ec81416_4995_1_209 (ec81416_4995_1_2584 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)

private theorem ec81416_4995_1_2625 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2626 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2601 i k)

private theorem ec81416_4995_1_2628 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748778545172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748778545172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)

private theorem ec81416_4995_1_2629 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_4995_1_2279 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_4995_1_2265 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_4995_1_2344 i)

private theorem ec81416_4995_1_2630 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2601 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2601 i k)

private theorem ec81416_4995_1_2631 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_198 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2632 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748778545172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748778545172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_209 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)

private theorem ec81416_4995_1_2633 :
    ∀ (i : Nat) (k y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2601 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2601 i k) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2601 i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec81416_4995_1_2634 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2627 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2627 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2627 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2627 i)

private theorem ec81416_4995_1_2635 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2621 i)

private theorem ec81416_4995_1_2636 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2627 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2627 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2627 i)

private theorem ec81416_4995_1_2637 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2627 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2627 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2627 i)

private theorem ec81416_4995_1_2638 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2627 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2627 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2627 i)

private theorem ec81416_4995_1_2639 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2621 i)

private theorem ec81416_4995_1_2640 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) ec81416_4995_1_371 (ec81416_4995_1_2608 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)

private theorem ec81416_4995_1_2641 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_371 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)

private theorem ec81416_4995_1_2643 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_371 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)

private theorem ec81416_4995_1_2644 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)

private theorem ec81416_4995_1_2646 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_325 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2648 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2649 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2650 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2627 i) ec81416_4995_1_153 ec81416_4995_1_309 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2627 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_309) :=
  fun (i : Nat) ↦ ec81416_4995_1_2637 i ec81416_4995_1_153 ec81416_4995_1_309

private theorem ec81416_4995_1_2651 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_4995_1_2302 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_4995_1_2281 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_4995_1_2302 i) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_4995_1_2372 i)

private theorem ec81416_4995_1_2652 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_325 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2653 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2654 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2657 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_325 (ec81416_4995_1_2620 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2659 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2660 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2661 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) ec81416_4995_1_31 ec81416_4995_1_521 :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) ec81416_4995_1_31 (ec81416_4995_1_2259 i k) ec81416_4995_1_521 (ec81416_4995_1_2362 i k)

private theorem ec81416_4995_1_2662 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2664 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2665 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2666 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2667 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2672 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2232 D c (nat_lit 1) (ec81416_4995_1_2245 i) (ec81416_4995_1_2589 D c i genericMarker)

private theorem ec81416_4995_1_2673 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) ec81416_4995_1_153 ec81416_4995_1_445 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_445) :=
  fun (i : Nat) ↦ ec81416_4995_1_2664 i ec81416_4995_1_153 ec81416_4995_1_445

private theorem ec81416_4995_1_2678 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)

private theorem ec81416_4995_1_2679 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) d t :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)

private theorem ec81416_4995_1_2681 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_320 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)

private theorem ec81416_4995_1_2682 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_320 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)

private theorem ec81416_4995_1_2683 :
    ∀ (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2677 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2677 c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2677 c i k) (Nat.add k_1 l) Bool.false :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2677 c i k)

private theorem ec81416_4995_1_2684 :
    ∀ (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2677 c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2677 c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2677 c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2677 c i k)

private theorem ec81416_4995_1_2697 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2357 k) ec81416_4995_1_12 (ec81416_4995_1_2298 k) :=
  fun (k : Real) ↦ ec81416_4995_1_216 (ec81416_4995_1_2357 k) ec81416_4995_1_12 (ec81416_4995_1_2235 k) (ec81416_4995_1_2298 k) (ec81416_4995_1_2385 k)

private theorem ec81416_4995_1_2700 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_376 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2701 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2702 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_376 (ec81416_4995_1_2676 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2704 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_376 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2705 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2706 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2707 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2708 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2709 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2711 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_242 ec81416_4995_1_1362 :=
  fun (i : Nat) ↦ ec81416_4995_1_2405 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)

private theorem ec81416_4995_1_2716 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) ec81416_4995_1_153 ec81416_4995_1_572 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_572) :=
  fun (i : Nat) ↦ ec81416_4995_1_2707 i ec81416_4995_1_153 ec81416_4995_1_572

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

private theorem ec81416_4995_1_2739 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_104 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2370 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831848)) (ec81416_4995_1_2661 i k)

private theorem ec81416_4995_1_2740 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2259 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 ec81416_4995_1_105) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2434 i k ec81416_4995_1_105 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k) (ec81416_4995_1_2421 i k)

private theorem ec81416_4995_1_2742 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2245 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2245 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2257 i k (ec81416_4995_1_2728 D c i genericMarker)

private theorem ec81416_4995_1_2744 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2728 D c i genericMarker)

private theorem ec81416_4995_1_2745 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) ec81416_4995_1_112 (ec81416_4995_1_2322 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2463 i k ec81416_4995_1_112 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2322 i k) (ec81416_4995_1_2462 i k)

private theorem ec81416_4995_1_2749 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) ec81416_4995_1_12 (ec81416_4995_1_2327 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_216 (ec81416_4995_1_2448 i) ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)

private theorem ec81416_4995_1_2752 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i) ec81416_4995_1_100 (ec81416_4995_1_2290 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2497 i ec81416_4995_1_100 (ec81416_4995_1_2272 i) (ec81416_4995_1_2290 i) (ec81416_4995_1_2492 i)

private theorem ec81416_4995_1_2754 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) ec81416_4995_1_126 (ec81416_4995_1_2310 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2471 i ec81416_4995_1_126 (ec81416_4995_1_2297 i) (ec81416_4995_1_2310 i) (ec81416_4995_1_2467 i)

private theorem ec81416_4995_1_2755 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2224 D c (nat_lit 0) (ec81416_4995_1_2299 i) (ec81416_4995_1_2232 D c (nat_lit 0) (ec81416_4995_1_2272 i) (ec81416_4995_1_2672 D c i genericMarker))

private theorem ec81416_4995_1_2756 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2227 D c (ec81416_4995_1_2272 i) (ec81416_4995_1_2231 D c) (ec81416_4995_1_2727 D c i genericMarker)

private theorem ec81416_4995_1_2757 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) ec81416_4995_1_126 (ec81416_4995_1_2333 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2469 i ec81416_4995_1_126 (ec81416_4995_1_2279 i) (ec81416_4995_1_2333 i) (ec81416_4995_1_2485 i)

private theorem ec81416_4995_1_2759 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_143 ec81416_4995_1_828 :=
  fun (i : Nat) ↦ ec81416_4995_1_2405 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i)

private theorem ec81416_4995_1_2763 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i) ec81416_4995_1_12 (ec81416_4995_1_2336 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_216 (ec81416_4995_1_2480 i) ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i)

private theorem ec81416_4995_1_2765 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) ec81416_4995_1_106 (ec81416_4995_1_2330 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2519 i ec81416_4995_1_106 (ec81416_4995_1_2265 i) (ec81416_4995_1_2330 i) (ec81416_4995_1_2517 i)

private theorem ec81416_4995_1_2772 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_622 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k)

private theorem ec81416_4995_1_2773 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_622 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k)

private theorem ec81416_4995_1_2774 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k)

private theorem ec81416_4995_1_2775 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_124 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2419 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284)) (ec81416_4995_1_2725 i k)

private theorem ec81416_4995_1_2776 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699349008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699349008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699349008) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) d t :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k)

private theorem ec81416_4995_1_2778 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) ec81416_4995_1_125 (ec81416_4995_1_2425 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2537 i k ec81416_4995_1_125 ec81416_4995_1_763 (ec81416_4995_1_2425 i k) (ec81416_4995_1_2549 i k)

private theorem ec81416_4995_1_2780 :
    ∀ (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2771 c i k)

private theorem ec81416_4995_1_2781 :
    ∀ (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2771 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2771 c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) (Nat.add k_1 l) Bool.true :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2771 c i k)

private theorem ec81416_4995_1_2782 :
    ∀ (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2771 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2771 c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) (Nat.add k_1 l) Bool.false :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2771 c i k)

private theorem ec81416_4995_1_2783 :
    ∀ (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2771 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2771 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2771 c i k)

private theorem ec81416_4995_1_2784 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) ec81416_4995_1_136 (ec81416_4995_1_2346 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2533 i ec81416_4995_1_136 (ec81416_4995_1_2265 i) (ec81416_4995_1_2346 i) (ec81416_4995_1_2552 i)

private theorem ec81416_4995_1_2785 :
    ∀ (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2771 c i k)

private theorem ec81416_4995_1_2787 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) ec81416_4995_1_181 (ec81416_4995_1_2358 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2535 i k ec81416_4995_1_181 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2358 i k) (ec81416_4995_1_2551 i k)

private theorem ec81416_4995_1_2789 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2237 i) (ec81416_4995_1_2245 i) ((ec81416_4995_1_2247 i).2.1 (ec81416_4995_1_2744 D c i genericMarker))

private theorem ec81416_4995_1_2794 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) (ec81416_4995_1_2253 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 ec81416_4995_1_105) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2526 c i k ec81416_4995_1_105 (ec81416_4995_1_2253 i) (ec81416_4995_1_2440 c i k) (ec81416_4995_1_2528 c i k)

private theorem ec81416_4995_1_2800 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) ec81416_4995_1_105 (ec81416_4995_1_2440 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2530 c i k ec81416_4995_1_105 (ec81416_4995_1_2253 i) (ec81416_4995_1_2440 c i k) (ec81416_4995_1_2528 c i k)

private theorem ec81416_4995_1_2802 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) ec81416_4995_1_122 (ec81416_4995_1_2348 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2580 i ec81416_4995_1_122 (ec81416_4995_1_2302 i) (ec81416_4995_1_2348 i) (ec81416_4995_1_2583 i)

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

private theorem ec81416_4995_1_2813 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) ec81416_4995_1_20 (ec81416_4995_1_2367 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) ec81416_4995_1_20 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2367 i k) (ec81416_4995_1_2610 i k)

private theorem ec81416_4995_1_2819 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) (ec81416_4995_1_2245 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_188 ec81416_4995_1_28) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2453 i k ec81416_4995_1_28 (ec81416_4995_1_2245 i) (ec81416_4995_1_2241 k) (ec81416_4995_1_2745 i k)

private theorem ec81416_4995_1_2820 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) ec81416_4995_1_28 (ec81416_4995_1_2241 k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2463 i k ec81416_4995_1_28 (ec81416_4995_1_2245 i) (ec81416_4995_1_2241 k) (ec81416_4995_1_2745 i k)

private theorem ec81416_4995_1_2821 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2273 i)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2256 i) (ec81416_4995_1_2273 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2256 i) (ec81416_4995_1_2242 i) (ec81416_4995_1_2273 i) (ec81416_4995_1_2729 i) (ec81416_4995_1_2243 i))

private theorem ec81416_4995_1_2822 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_133 (ec81416_4995_1_2386 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2625 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i)

private theorem ec81416_4995_1_2825 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) ec81416_4995_1_117 (ec81416_4995_1_2395 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2628 i ec81416_4995_1_117 (ec81416_4995_1_2302 i) (ec81416_4995_1_2395 i) (ec81416_4995_1_2624 i)

private theorem ec81416_4995_1_2827 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i) ec81416_4995_1_67 ec81416_4995_1_518 :=
  fun (i : Nat) ↦ ec81416_4995_1_2497 i ec81416_4995_1_67 (ec81416_4995_1_2245 i) ec81416_4995_1_518 (ec81416_4995_1_2752 i)

private theorem ec81416_4995_1_2856 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) ec81416_4995_1_35 ec81416_4995_1_444 :=
  fun (i : Nat) ↦ ec81416_4995_1_2471 i ec81416_4995_1_35 (ec81416_4995_1_2281 i) ec81416_4995_1_444 (ec81416_4995_1_2754 i)

private theorem ec81416_4995_1_2860 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) ec81416_4995_1_186 (ec81416_4995_1_2546 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2644 i ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i) (ec81416_4995_1_2640 i)

private theorem ec81416_4995_1_2861 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) ec81416_4995_1_35 ec81416_4995_1_444 :=
  fun (i : Nat) ↦ ec81416_4995_1_2469 i ec81416_4995_1_35 (ec81416_4995_1_2297 i) ec81416_4995_1_444 (ec81416_4995_1_2757 i)

private theorem ec81416_4995_1_2870 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_237 (ec81416_4995_1_2452 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)

private theorem ec81416_4995_1_2872 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) ec81416_4995_1_65 ec81416_4995_1_448 :=
  fun (i : Nat) ↦ ec81416_4995_1_2519 i ec81416_4995_1_65 (ec81416_4995_1_2272 i) ec81416_4995_1_448 (ec81416_4995_1_2765 i)

private theorem ec81416_4995_1_2873 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) k (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2423 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2807 i k)

private theorem ec81416_4995_1_2875 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)

private theorem ec81416_4995_1_2877 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_785 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)

private theorem ec81416_4995_1_2879 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_785 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)

private theorem ec81416_4995_1_2880 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)

private theorem ec81416_4995_1_2881 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2876 D c i k)

private theorem ec81416_4995_1_2882 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2876 D c i k)

private theorem ec81416_4995_1_2883 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2876 D c i k)

private theorem ec81416_4995_1_2884 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2876 D c i k)

private theorem ec81416_4995_1_2885 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2876 D c i k)

private theorem ec81416_4995_1_2886 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2876 D c i k)

private theorem ec81416_4995_1_2887 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2876 D c i k)

private theorem ec81416_4995_1_2891 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_153) ec81416_4995_1_823 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153)) (Nat.mul n ec81416_4995_1_823) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2887 D c i k ec81416_4995_1_153 ec81416_4995_1_823

private theorem ec81416_4995_1_2892 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) ec81416_4995_1_763 ec81416_4995_1_1032 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_763) (Nat.mul n ec81416_4995_1_1032) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2886 D c i k ec81416_4995_1_763 ec81416_4995_1_1032

private theorem ec81416_4995_1_2897 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_357 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2415 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4995_1_2812 i)

private theorem ec81416_4995_1_2904 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) ec81416_4995_1_30 ec81416_4995_1_421 :=
  fun (i : Nat) ↦ ec81416_4995_1_2533 i ec81416_4995_1_30 (ec81416_4995_1_2279 i) ec81416_4995_1_421 (ec81416_4995_1_2784 i)

private theorem ec81416_4995_1_2905 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) ec81416_4995_1_113 (ec81416_4995_1_2251 k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2535 i k ec81416_4995_1_113 (ec81416_4995_1_2245 i) (ec81416_4995_1_2251 k) (ec81416_4995_1_2787 i k)

private theorem ec81416_4995_1_2912 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) ec81416_4995_1_188 (ec81416_4995_1_2562 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2679 c i k ec81416_4995_1_188 (ec81416_4995_1_2253 i) (ec81416_4995_1_2562 c i k) (ec81416_4995_1_2678 c i k)

private theorem ec81416_4995_1_2914 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) ec81416_4995_1_27 (ec81416_4995_1_2360 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2537 i k ec81416_4995_1_27 ec81416_4995_1_273 (ec81416_4995_1_2360 i k) (ec81416_4995_1_2778 i k)

private theorem ec81416_4995_1_2916 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) ec81416_4995_1_49 ec81416_4995_1_505 :=
  fun (i : Nat) ↦ ec81416_4995_1_2580 i ec81416_4995_1_49 (ec81416_4995_1_2281 i) ec81416_4995_1_505 (ec81416_4995_1_2802 i)

private theorem ec81416_4995_1_2919 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_194 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2499 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961786114068)) (ec81416_4995_1_2827 i)

private theorem ec81416_4995_1_2923 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) ec81416_4995_1_12 (ec81416_4995_1_2359 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2530 c i k ec81416_4995_1_12 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2359 c i k) (ec81416_4995_1_2800 c i k)

private theorem ec81416_4995_1_2924 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) (ec81416_4995_1_2223 c k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 ec81416_4995_1_12) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2526 c i k ec81416_4995_1_12 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2359 c i k) (ec81416_4995_1_2800 c i k)

private theorem ec81416_4995_1_2929 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) ec81416_4995_1_21 ec81416_4995_1_496 :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2592 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k)

private theorem ec81416_4995_1_2933 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_180 (ec81416_4995_1_2655 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i)

private theorem ec81416_4995_1_2934 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_846 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)

private theorem ec81416_4995_1_2935 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)

private theorem ec81416_4995_1_2937 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_846 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)

private theorem ec81416_4995_1_2938 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)

private theorem ec81416_4995_1_2941 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add k_1 l) Bool.true :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2931 i k)

private theorem ec81416_4995_1_2942 :
    ∀ (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2931 i k)

private theorem ec81416_4995_1_2943 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2931 i k)

private theorem ec81416_4995_1_2944 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2931 i k)

private theorem ec81416_4995_1_2945 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2931 i k)

private theorem ec81416_4995_1_2946 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2931 i k)

private theorem ec81416_4995_1_2954 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_58 ec81416_4995_1_457 :=
  fun (i : Nat) ↦ ec81416_4995_1_2625 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i)

private theorem ec81416_4995_1_2955 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) ec81416_4995_1_71 ec81416_4995_1_439 :=
  fun (i : Nat) ↦ ec81416_4995_1_2628 i ec81416_4995_1_71 (ec81416_4995_1_2335 i) ec81416_4995_1_439 (ec81416_4995_1_2825 i)

private theorem ec81416_4995_1_2960 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_42 (ec81416_4995_1_2438 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2606 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)

private theorem ec81416_4995_1_2963 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) ec81416_4995_1_53 ec81416_4995_1_410 :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2535 i k ec81416_4995_1_53 k ec81416_4995_1_410 (ec81416_4995_1_2905 i k)

private theorem ec81416_4995_1_2971 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2265 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2293 i (ec81416_4995_1_2265 i) (ec81416_4995_1_2756 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_4995_1_2245 i) (ec81416_4995_1_2237 i) (ec81416_4995_1_2262 i) (ec81416_4995_1_2728 D c i genericMarker))

private theorem ec81416_4995_1_2974 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_99 (ec81416_4995_1_2388 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i)

private theorem ec81416_4995_1_2979 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) ec81416_4995_1_137 (ec81416_4995_1_2474 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2644 i ec81416_4995_1_137 ec81416_4995_1_273 (ec81416_4995_1_2474 i) (ec81416_4995_1_2860 i)

private theorem ec81416_4995_1_3001 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2316 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 (nat_lit 1)) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2544 c i k (nat_lit 1) (ec81416_4995_1_2316 c i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2923 c i k)

private theorem ec81416_4995_1_3013 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_343 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2527 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831888)) (ec81416_4995_1_2963 i k)

private theorem ec81416_4995_1_3014 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_209 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2619 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2748778545172)) (ec81416_4995_1_2955 i)

private theorem ec81416_4995_1_3019 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) ec81416_4995_1_112 (ec81416_4995_1_2494 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2679 c i k ec81416_4995_1_112 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2494 c i k) (ec81416_4995_1_2912 c i k)

private theorem ec81416_4995_1_3042 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ (ec81416_4995_1_2305 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2242 i) (ec81416_4995_1_2256 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) ((ec81416_4995_1_2284 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2237 i) (ec81416_4995_1_2728 D c i genericMarker) (ec81416_4995_1_2262 i))) (ec81416_4995_1_2407 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2256 i) (ec81416_4995_1_2242 i) (ec81416_4995_1_2729 i)))

private theorem ec81416_4995_1_3048 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_11 ec81416_4995_1_476 :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i)

private theorem ec81416_4995_1_3049 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_149 (ec81416_4995_1_2470 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i)

private theorem ec81416_4995_1_3053 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)

private theorem ec81416_4995_1_3054 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)

private theorem ec81416_4995_1_3055 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1105 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)

private theorem ec81416_4995_1_3057 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1105 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)

private theorem ec81416_4995_1_3058 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_3056 D c i k)

private theorem ec81416_4995_1_3059 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_3056 D c i k)

private theorem ec81416_4995_1_3060 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_3056 D c i k)

private theorem ec81416_4995_1_3061 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_3056 D c i k)

private theorem ec81416_4995_1_3062 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_3056 D c i k)

private theorem ec81416_4995_1_3063 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_3056 D c i k)

private theorem ec81416_4995_1_3064 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_3056 D c i k)

private theorem ec81416_4995_1_3065 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) ec81416_4995_1_24 (ec81416_4995_1_2402 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2644 i ec81416_4995_1_24 ec81416_4995_1_153 (ec81416_4995_1_2402 i) (ec81416_4995_1_2979 i)

private theorem ec81416_4995_1_3066 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_371 ec81416_4995_1_24) :=
  fun (i : Nat) ↦ ec81416_4995_1_2643 i ec81416_4995_1_24 ec81416_4995_1_153 (ec81416_4995_1_2402 i) (ec81416_4995_1_2979 i)

private theorem ec81416_4995_1_3069 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) ec81416_4995_1_567 (ec81416_4995_1_2746 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2776 c i k ec81416_4995_1_567 (ec81416_4995_1_2253 i) (ec81416_4995_1_2746 c i k) (ec81416_4995_1_2774 c i k)

private theorem ec81416_4995_1_3072 :
    ∀ (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2267 i) (ec81416_4995_1_2259 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) (Nat.add ec81416_4995_1_587 ec81416_4995_1_610) Bool.true :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2454 i k) (ec81416_4995_1_2267 i) (ec81416_4995_1_2259 i k) ec81416_4995_1_587 ec81416_4995_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2454 i k) (ec81416_4995_1_2245 i) ec81416_4995_1_470 (nat_lit 2) (ec81416_4995_1_2465 i k ec81416_4995_1_28 (ec81416_4995_1_2245 i) (ec81416_4995_1_2241 k) (ec81416_4995_1_2745 i k))) (ec81416_4995_1_2453 i k ec81416_4995_1_112 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2322 i k) (ec81416_4995_1_2462 i k))

private theorem ec81416_4995_1_3073 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1157 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)

private theorem ec81416_4995_1_3075 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)

private theorem ec81416_4995_1_3076 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)

private theorem ec81416_4995_1_3077 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1157 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)

private theorem ec81416_4995_1_3078 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_3074 D c i k)

private theorem ec81416_4995_1_3079 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_3074 D c i k)

private theorem ec81416_4995_1_3080 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_3074 D c i k)

private theorem ec81416_4995_1_3081 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_3074 D c i k)

private theorem ec81416_4995_1_3082 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_3074 D c i k)

private theorem ec81416_4995_1_3083 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_3074 D c i k)

private theorem ec81416_4995_1_3084 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_3074 D c i k)

private theorem ec81416_4995_1_3091 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_256 (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (Nat.add ec81416_4995_1_872 ec81416_4995_1_908) ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (Nat.mul (nat_lit 2097152) ec81416_4995_1_305) (ec81416_4995_1_247 ec81416_4995_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2222 D c) ec81416_4995_1_153 ec81416_4995_1_305 (nat_lit 2097152) (ec81416_4995_1_2216 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2220 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2222 D c) ec81416_4995_1_872 ec81416_4995_1_908 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2222 D c) ec81416_4995_1_808 Bool.false (nat_lit 1048575) (ec81416_4995_1_2234 D c ec81416_4995_1_270 ec81416_4995_1_741 ec81416_4995_1_409 ec81416_4995_1_488 (ec81416_4995_1_2225 D c ec81416_4995_1_153 ec81416_4995_1_351 (nat_lit 2) (ec81416_4995_1_2220 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_4995_1_741 ec81416_4995_1_270 ec81416_4995_1_969))) (ec81416_4995_1_2234 D c ec81416_4995_1_777 (ec81416_4995_1_2230 D c) ec81416_4995_1_543 ec81416_4995_1_534 (ec81416_4995_1_2225 D c ec81416_4995_1_741 ec81416_4995_1_414 (nat_lit 1048576) (ec81416_4995_1_2220 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (ec81416_4995_1_2219 D c)))) (ec81416_4995_1_2755 D c i genericMarker)

private theorem ec81416_4995_1_3093 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)

private theorem ec81416_4995_1_3094 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1208 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)

private theorem ec81416_4995_1_3095 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1208 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)

private theorem ec81416_4995_1_3096 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)

private theorem ec81416_4995_1_3097 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3098 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3099 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3100 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3101 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3102 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3103 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3104 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_325 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2646 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i)

private theorem ec81416_4995_1_3105 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3106 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3107 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) Bool.true → @LE.le Real Real.instLE (ec81416_4995_1_2245 i) k :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) (ec81416_4995_1_2245 i) k ec81416_4995_1_467 (ec81416_4995_1_249 (nat_lit 1)) (ec81416_4995_1_2819 i k) (ec81416_4995_1_2465 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_4995_1_2820 i k)) (nat_lit 0) ((by decide +kernel)) Bool.true

private theorem ec81416_4995_1_3108 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) ec81416_4995_1_28 (ec81416_4995_1_2334 i) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2679 c i k ec81416_4995_1_28 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2334 i) (ec81416_4995_1_3019 c i k)

private theorem ec81416_4995_1_3142 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_376 ec81416_4995_1_29) :=
  fun (i : Nat) ↦ ec81416_4995_1_2704 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3143 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_29 (ec81416_4995_1_2400 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3149 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) (Nat.add ec81416_4995_1_760 ec81416_4995_1_533) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2429 i k) (ec81416_4995_1_2268 i k) (ec81416_4995_1_2259 i k) ec81416_4995_1_760 ec81416_4995_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2429 i k) k (ec81416_4995_1_2245 i) ec81416_4995_1_338 ec81416_4995_1_436 (ec81416_4995_1_2434 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2807 i k)) (ec81416_4995_1_2434 i k ec81416_4995_1_12 (ec81416_4995_1_2245 i) (ec81416_4995_1_2246 k) (ec81416_4995_1_2734 i k))) (ec81416_4995_1_2423 i k ec81416_4995_1_105 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k) (ec81416_4995_1_2421 i k)) (ec81416_4995_1_2250 i k)

private theorem ec81416_4995_1_3150 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_742 (ec81416_4995_1_2824 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2880 D c i k ec81416_4995_1_742 (ec81416_4995_1_2282 k) (ec81416_4995_1_2824 D c i k) (ec81416_4995_1_2875 D c i k)

private theorem ec81416_4995_1_3152 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) ec81416_4995_1_481 (ec81416_4995_1_2730 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2776 c i k ec81416_4995_1_481 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2730 c i k) (ec81416_4995_1_3069 c i k)

private theorem ec81416_4995_1_3153 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) ec81416_4995_1_890 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) (Bool.or Bool.false Bool.true) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2454 i k) ec81416_4995_1_1070 ec81416_4995_1_890 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2454 i k) (ec81416_4995_1_2259 i k) (ec81416_4995_1_2268 i k) ec81416_4995_1_571 ec81416_4995_1_773 (ec81416_4995_1_2465 i k ec81416_4995_1_112 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2322 i k) (ec81416_4995_1_2462 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2454 i k) k (ec81416_4995_1_2245 i) ec81416_4995_1_390 ec81416_4995_1_467 (ec81416_4995_1_2453 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_4995_1_2820 i k)) (ec81416_4995_1_2819 i k)) (ec81416_4995_1_2250 i k))

private theorem ec81416_4995_1_3155 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_791 (ec81416_4995_1_2894 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_791 (ec81416_4995_1_2302 i) (ec81416_4995_1_2894 i k) (ec81416_4995_1_2935 i k)

private theorem ec81416_4995_1_3160 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) ec81416_4995_1_328 (ec81416_4995_1_2680 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2776 c i k ec81416_4995_1_328 (ec81416_4995_1_2302 i) (ec81416_4995_1_2680 c i k) (ec81416_4995_1_3152 c i k)

private theorem ec81416_4995_1_3161 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) (Nat.add ec81416_4995_1_869 ec81416_4995_1_353) Bool.false :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2529 c i k) (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_869 ec81416_4995_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2529 c i k) (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_436 ec81416_4995_1_588 (ec81416_4995_1_2544 c i k ec81416_4995_1_12 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2359 c i k) (ec81416_4995_1_2800 c i k)) (ec81416_4995_1_2544 c i k ec81416_4995_1_105 (ec81416_4995_1_2253 i) (ec81416_4995_1_2440 c i k) (ec81416_4995_1_2528 c i k))) (ec81416_4995_1_2526 c i k (nat_lit 1) (ec81416_4995_1_2316 c i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2923 c i k)) (ec81416_4995_1_2318 c i k)

private theorem ec81416_4995_1_3165 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_709 (ec81416_4995_1_2798 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2880 D c i k ec81416_4995_1_709 (ec81416_4995_1_2299 i) (ec81416_4995_1_2798 D c i k) (ec81416_4995_1_3150 D c i k)

private theorem ec81416_4995_1_3168 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) ec81416_4995_1_185 (ec81416_4995_1_2539 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2776 c i k ec81416_4995_1_185 (ec81416_4995_1_2307 i) (ec81416_4995_1_2539 c i k) (ec81416_4995_1_3160 c i k)

private theorem ec81416_4995_1_3170 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_766 (ec81416_4995_1_2867 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_766 (ec81416_4995_1_2265 i) (ec81416_4995_1_2867 i k) (ec81416_4995_1_3155 i k)

private theorem ec81416_4995_1_3173 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_1085 (ec81416_4995_1_3040 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_1085 (ec81416_4995_1_2302 i) (ec81416_4995_1_3040 D c i k) (ec81416_4995_1_3053 D c i k)

private theorem ec81416_4995_1_3174 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_1124 (ec81416_4995_1_3046 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_1124 (ec81416_4995_1_2302 i) (ec81416_4995_1_3046 D c i k) (ec81416_4995_1_3076 D c i k)

private theorem ec81416_4995_1_3175 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) ec81416_4995_1_95 (ec81416_4995_1_2343 i) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2776 c i k ec81416_4995_1_95 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2343 i) (ec81416_4995_1_3168 c i k)

private theorem ec81416_4995_1_3176 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (ec81416_4995_1_2230 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_785 ec81416_4995_1_639) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2879 D c i k ec81416_4995_1_639 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2768 D i k) (ec81416_4995_1_3165 D c i k)

private theorem ec81416_4995_1_3177 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_639 (ec81416_4995_1_2768 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2880 D c i k ec81416_4995_1_639 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2768 D i k) (ec81416_4995_1_3165 D c i k)

private theorem ec81416_4995_1_3180 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (ec81416_4995_1_2302 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1208 ec81416_4995_1_1178) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3094 D c i k ec81416_4995_1_1178 (ec81416_4995_1_2302 i) (ec81416_4995_1_3087 D c i k) (ec81416_4995_1_3093 D c i k)

private theorem ec81416_4995_1_3181 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1178 (ec81416_4995_1_3087 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1178 (ec81416_4995_1_2302 i) (ec81416_4995_1_3087 D c i k) (ec81416_4995_1_3093 D c i k)

private theorem ec81416_4995_1_3186 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) ec81416_4995_1_18 ec81416_4995_1_517 :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2776 c i k ec81416_4995_1_18 (ec81416_4995_1_2278 i) ec81416_4995_1_517 (ec81416_4995_1_3175 c i k)

private theorem ec81416_4995_1_3195 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_747 (ec81416_4995_1_2814 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_747 (ec81416_4995_1_2272 i) (ec81416_4995_1_2814 i k) (ec81416_4995_1_3170 i k)

private theorem ec81416_4995_1_3196 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_622 (nat_lit 1)) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2773 c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699349008)) (ec81416_4995_1_3186 c i k)

private theorem ec81416_4995_1_3198 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_597 (ec81416_4995_1_2732 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2880 D c i k ec81416_4995_1_597 (ec81416_4995_1_2383 i k) (ec81416_4995_1_2732 D i k) (ec81416_4995_1_3177 D c i k)

private theorem ec81416_4995_1_3199 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2281 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_204 (ec81416_4995_1_2448 i) (Nat.add ec81416_4995_1_492 ec81416_4995_1_740) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (nat_lit 0) ec81416_4995_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2457 i)) (ec81416_4995_1_2456 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2457 i) ec81416_4995_1_492 ec81416_4995_1_740 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2457 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2265 i) (nat_lit 0) ec81416_4995_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2457 i)) (ec81416_4995_1_2464 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (ec81416_4995_1_2971 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2457 i) (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_339 ec81416_4995_1_329 (ec81416_4995_1_2456 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2457 i) (ec81416_4995_1_2279 i) ec81416_4995_1_195 (nat_lit 2) (ec81416_4995_1_2464 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i))) (ec81416_4995_1_2629 i)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2393 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2821 i))

private theorem ec81416_4995_1_3204 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_1014 (ec81416_4995_1_3011 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_1014 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_3011 D c i k) (ec81416_4995_1_3173 D c i k)

private theorem ec81416_4995_1_3205 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_473 (ec81416_4995_1_2723 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2880 D c i k ec81416_4995_1_473 ec81416_4995_1_763 (ec81416_4995_1_2723 D i k) (ec81416_4995_1_3198 D c i k)

private theorem ec81416_4995_1_3207 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) ec81416_4995_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_785 ec81416_4995_1_473) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2879 D c i k ec81416_4995_1_473 ec81416_4995_1_763 (ec81416_4995_1_2723 D i k) (ec81416_4995_1_3198 D c i k)

private theorem ec81416_4995_1_3210 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_695 (ec81416_4995_1_2792 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_695 (ec81416_4995_1_2279 i) (ec81416_4995_1_2792 i k) (ec81416_4995_1_3195 i k)

private theorem ec81416_4995_1_3211 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_1086 (ec81416_4995_1_3018 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_1086 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_3018 D c i k) (ec81416_4995_1_3174 D c i k)

private theorem ec81416_4995_1_3216 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec81416_4995_1_763) (Nat.mul (nat_lit 8) ec81416_4995_1_1032) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2892 D c i k (nat_lit 8) (ec81416_4995_1_3207 D c i k)

private theorem ec81416_4995_1_3219 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2316 c i k) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_337 (ec81416_4995_1_2518 c i k) (ec81416_4995_1_618 ec81416_4995_1_1350) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2316 c i k) (nat_lit 0) ec81416_4995_1_338 (ec81416_4995_1_2566 c i k) (ec81416_4995_1_3001 c i k) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2573 c i k ec81416_4995_1_599 ec81416_4995_1_1350 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2529 c i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2223 c k) (nat_lit 0) ec81416_4995_1_432 (ec81416_4995_1_2560 c i k) (ec81416_4995_1_2924 c i k) (ec81416_4995_1_2355 c hc k a)) (ec81416_4995_1_2573 c i k ec81416_4995_1_624 ec81416_4995_1_1088 Bool.false Bool.false (ec81416_4995_1_2554 c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2253 i) (nat_lit 0) ec81416_4995_1_533 (ec81416_4995_1_2560 c i k) (ec81416_4995_1_2794 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) (ec81416_4995_1_2394 i) (ec81416_4995_1_2455 i))) (ec81416_4995_1_3161 c i k)))

private theorem ec81416_4995_1_3220 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_380 (ec81416_4995_1_2690 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2880 D c i k ec81416_4995_1_380 (ec81416_4995_1_174 D) (ec81416_4995_1_2690 D i k) (ec81416_4995_1_3205 D c i k)

private theorem ec81416_4995_1_3221 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1152 (ec81416_4995_1_3070 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1152 (ec81416_4995_1_2307 i) (ec81416_4995_1_3070 D c i k) (ec81416_4995_1_3181 D c i k)

private theorem ec81416_4995_1_3222 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2307 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1208 ec81416_4995_1_1152) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3095 D c i k ec81416_4995_1_1152 (ec81416_4995_1_2307 i) (ec81416_4995_1_3070 D c i k) (ec81416_4995_1_3181 D c i k)

private theorem ec81416_4995_1_3225 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_645 (ec81416_4995_1_2753 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_645 (ec81416_4995_1_2297 i) (ec81416_4995_1_2753 i k) (ec81416_4995_1_3210 i k)

private theorem ec81416_4995_1_3234 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (ec81416_4995_1_2414 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_785 ec81416_4995_1_222) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2879 D c i k ec81416_4995_1_222 (ec81416_4995_1_2414 D i k) (ec81416_4995_1_2473 i k) (ec81416_4995_1_3220 D c i k)

private theorem ec81416_4995_1_3235 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_222 (ec81416_4995_1_2473 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2880 D c i k ec81416_4995_1_222 (ec81416_4995_1_2414 D i k) (ec81416_4995_1_2473 i k) (ec81416_4995_1_3220 D c i k)

private theorem ec81416_4995_1_3241 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_1006 (ec81416_4995_1_2978 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_1006 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2978 D c i k) (ec81416_4995_1_3204 D c i k)

private theorem ec81416_4995_1_3244 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) (ec81416_4995_1_2321 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_846 ec81416_4995_1_575) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2934 i k ec81416_4995_1_575 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2726 i k) (ec81416_4995_1_3225 i k)

private theorem ec81416_4995_1_3245 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_575 (ec81416_4995_1_2726 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_575 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2726 i k) (ec81416_4995_1_3225 i k)

private theorem ec81416_4995_1_3246 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_108 (ec81416_4995_1_2418 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2880 D c i k ec81416_4995_1_108 ec81416_4995_1_741 (ec81416_4995_1_2418 i k) (ec81416_4995_1_3235 D c i k)

private theorem ec81416_4995_1_3247 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_1039 (ec81416_4995_1_3006 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_1039 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_3006 D c i k) (ec81416_4995_1_3211 D c i k)

private theorem ec81416_4995_1_3249 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_204 (ec81416_4995_1_2480 i) (Nat.add ec81416_4995_1_358 ec81416_4995_1_749) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) (nat_lit 0) ec81416_4995_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2493 i)) (ec81416_4995_1_2488 i ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2493 i) ec81416_4995_1_358 ec81416_4995_1_749 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2493 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2281 i) (nat_lit 0) ec81416_4995_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2493 i)) (ec81416_4995_1_2491 i (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2763 i)) (ec81416_4995_1_3199 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2493 i) (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_229 ec81416_4995_1_483 (ec81416_4995_1_2488 i (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2763 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2493 i) (ec81416_4995_1_2302 i) ec81416_4995_1_322 (nat_lit 2) (ec81416_4995_1_2491 i ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i))) (ec81416_4995_1_2651 i)))

private theorem ec81416_4995_1_3250 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_3 ec81416_4995_1_411 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2880 D c i k ec81416_4995_1_3 (ec81416_4995_1_2353 i k) ec81416_4995_1_411 (ec81416_4995_1_3246 D c i k)

private theorem ec81416_4995_1_3252 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_471 (ec81416_4995_1_2674 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_471 (ec81416_4995_1_2281 i) (ec81416_4995_1_2674 i k) (ec81416_4995_1_3245 i k)

private theorem ec81416_4995_1_3258 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1104 (ec81416_4995_1_3045 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1104 (ec81416_4995_1_2278 i) (ec81416_4995_1_3045 D c i k) (ec81416_4995_1_3221 D c i k)

private theorem ec81416_4995_1_3259 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_785 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2879 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 329849196485456)) (ec81416_4995_1_3250 D c i k)

private theorem ec81416_4995_1_3260 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_785 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2877 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 329849196485456)) (ec81416_4995_1_3250 D c i k)

private theorem ec81416_4995_1_3264 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_928 (ec81416_4995_1_2962 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_928 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2962 D c i k) (ec81416_4995_1_3241 D c i k)

private theorem ec81416_4995_1_3265 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_313 (ec81416_4995_1_2623 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_313 (ec81416_4995_1_2235 k) (ec81416_4995_1_2623 i k) (ec81416_4995_1_3252 i k)

private theorem ec81416_4995_1_3266 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_983 (ec81416_4995_1_2972 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_983 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2972 D c i k) (ec81416_4995_1_3247 D c i k)

private theorem ec81416_4995_1_3269 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_210 (ec81416_4995_1_2569 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_210 ec81416_4995_1_763 (ec81416_4995_1_2569 i k) (ec81416_4995_1_3265 i k)

private theorem ec81416_4995_1_3273 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_142 (ec81416_4995_1_2420 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_142 (ec81416_4995_1_2252 k) (ec81416_4995_1_2420 i k) (ec81416_4995_1_3269 i k)

private theorem ec81416_4995_1_3274 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1075 (ec81416_4995_1_3041 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1075 (ec81416_4995_1_2235 k) (ec81416_4995_1_3041 D c i k) (ec81416_4995_1_3258 D c i k)

private theorem ec81416_4995_1_3275 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_881 (ec81416_4995_1_2953 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_881 (ec81416_4995_1_2235 k) (ec81416_4995_1_2953 D c i k) (ec81416_4995_1_3264 D c i k)

private theorem ec81416_4995_1_3279 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)) (ec81416_4995_1_2235 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1157 ec81416_4995_1_939) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3077 D c i k ec81416_4995_1_939 (ec81416_4995_1_2235 k) (ec81416_4995_1_2964 D c i k) (ec81416_4995_1_3266 D c i k)

private theorem ec81416_4995_1_3280 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_939 (ec81416_4995_1_2964 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_939 (ec81416_4995_1_2235 k) (ec81416_4995_1_2964 D c i k) (ec81416_4995_1_3266 D c i k)

private theorem ec81416_4995_1_3281 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_14 (ec81416_4995_1_2356 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2938 i k ec81416_4995_1_14 ec81416_4995_1_153 (ec81416_4995_1_2356 i k) (ec81416_4995_1_3273 i k)

private theorem ec81416_4995_1_3282 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_846 ec81416_4995_1_14) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2934 i k ec81416_4995_1_14 ec81416_4995_1_153 (ec81416_4995_1_2356 i k) (ec81416_4995_1_3273 i k)

private theorem ec81416_4995_1_3286 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2278 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2316 c i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2294 i (ec81416_4995_1_2316 c i k) (ec81416_4995_1_3042 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) (Nat.add ec81416_4995_1_1262 ec81416_4995_1_1265) (ec81416_4995_1_2278 i) (ec81416_4995_1_2316 c i k) (ec81416_4995_1_402 (nat_lit 1)) (ec81416_4995_1_397 ec81416_4995_1_28) (ec81416_4995_1_2681 c i k (nat_lit 1) (ec81416_4995_1_2278 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_4995_1_3108 c i k)) (ec81416_4995_1_2682 c i k ec81416_4995_1_28 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2334 i) (ec81416_4995_1_3019 c i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2684 c i k ec81416_4995_1_1262 ec81416_4995_1_1265 Bool.false Bool.true (ec81416_4995_1_2683 c i k (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_1047 ec81416_4995_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2677 c i k) (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_666 ec81416_4995_1_690 (ec81416_4995_1_2682 c i k ec81416_4995_1_112 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2494 c i k) (ec81416_4995_1_2912 c i k)) (ec81416_4995_1_2682 c i k ec81416_4995_1_188 (ec81416_4995_1_2253 i) (ec81416_4995_1_2562 c i k) (ec81416_4995_1_2678 c i k))) (ec81416_4995_1_2681 c i k ec81416_4995_1_28 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2334 i) (ec81416_4995_1_3019 c i k)) (ec81416_4995_1_2318 c i k)) (ec81416_4995_1_2684 c i k ec81416_4995_1_942 ec81416_4995_1_703 Bool.false Bool.true (ec81416_4995_1_2683 c i k (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) ec81416_4995_1_508 ec81416_4995_1_704 (ec81416_4995_1_2682 c i k (nat_lit 1) (ec81416_4995_1_2278 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_4995_1_3108 c i k)) (ec81416_4995_1_2681 c i k ec81416_4995_1_188 (ec81416_4995_1_2253 i) (ec81416_4995_1_2562 c i k) (ec81416_4995_1_2678 c i k)) (ec81416_4995_1_2263 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2677 c i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2223 c k) (nat_lit 0) ec81416_4995_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2677 c i k)) (ec81416_4995_1_2681 c i k ec81416_4995_1_112 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2494 c i k) (ec81416_4995_1_2912 c i k)) (ec81416_4995_1_2355 c hc k a)))))

private theorem ec81416_4995_1_3287 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_863 (ec81416_4995_1_2947 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_863 (ec81416_4995_1_50 c) (ec81416_4995_1_2947 D c i k) (ec81416_4995_1_3275 D c i k)

private theorem ec81416_4995_1_3290 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1042 (ec81416_4995_1_3021 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1042 (ec81416_4995_1_50 c) (ec81416_4995_1_3021 D c i k) (ec81416_4995_1_3274 D c i k)

private theorem ec81416_4995_1_3291 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_911 (ec81416_4995_1_2958 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_911 (ec81416_4995_1_50 c) (ec81416_4995_1_2958 D c i k) (ec81416_4995_1_3280 D c i k)

private theorem ec81416_4995_1_3297 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_807 (ec81416_4995_1_2918 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_807 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2918 D c i k) (ec81416_4995_1_3287 D c i k)

private theorem ec81416_4995_1_3302 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_834 (ec81416_4995_1_2948 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_834 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2948 D c i k) (ec81416_4995_1_3291 D c i k)

private theorem ec81416_4995_1_3303 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_984 (ec81416_4995_1_3015 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_984 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3015 D c i k) (ec81416_4995_1_3290 D c i k)

private theorem ec81416_4995_1_3308 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_782 (ec81416_4995_1_2858 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_782 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2858 D c i k) (ec81416_4995_1_3297 D c i k)

private theorem ec81416_4995_1_3312 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_810 (ec81416_4995_1_2917 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_810 (ec81416_4995_1_2252 k) (ec81416_4995_1_2917 D c i k) (ec81416_4995_1_3302 D c i k)

private theorem ec81416_4995_1_3313 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_945 (ec81416_4995_1_3010 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_945 (ec81416_4995_1_2252 k) (ec81416_4995_1_3010 D c i k) (ec81416_4995_1_3303 D c i k)

private theorem ec81416_4995_1_3314 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_744 (ec81416_4995_1_2804 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_744 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2804 D c i k) (ec81416_4995_1_3308 D c i k)

private theorem ec81416_4995_1_3319 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_774 (ec81416_4995_1_2857 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_774 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2857 D c i k) (ec81416_4995_1_3312 D c i k)

private theorem ec81416_4995_1_3320 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_689 (ec81416_4995_1_2767 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_689 (ec81416_4995_1_2265 i) (ec81416_4995_1_2767 D c i k) (ec81416_4995_1_3314 D c i k)

private theorem ec81416_4995_1_3322 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_899 (ec81416_4995_1_2976 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_899 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2976 D c i k) (ec81416_4995_1_3313 D c i k)

private theorem ec81416_4995_1_3323 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_728 (ec81416_4995_1_2803 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_728 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2803 D c i k) (ec81416_4995_1_3319 D c i k)

private theorem ec81416_4995_1_3324 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)) (ec81416_4995_1_2272 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1105 ec81416_4995_1_637) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3055 D c i k ec81416_4995_1_637 (ec81416_4995_1_2272 i) (ec81416_4995_1_2748 D c i k) (ec81416_4995_1_3320 D c i k)

private theorem ec81416_4995_1_3325 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_637 (ec81416_4995_1_2748 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_637 (ec81416_4995_1_2272 i) (ec81416_4995_1_2748 D c i k) (ec81416_4995_1_3320 D c i k)

private theorem ec81416_4995_1_3330 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_864 (ec81416_4995_1_2966 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_864 (ec81416_4995_1_2253 i) (ec81416_4995_1_2966 D c i k) (ec81416_4995_1_3322 D c i k)

private theorem ec81416_4995_1_3331 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_698 (ec81416_4995_1_2766 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_698 (ec81416_4995_1_2265 i) (ec81416_4995_1_2766 D c i k) (ec81416_4995_1_3323 D c i k)

private theorem ec81416_4995_1_3332 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_570 (ec81416_4995_1_2722 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_570 (ec81416_4995_1_2279 i) (ec81416_4995_1_2722 D c i k) (ec81416_4995_1_3325 D c i k)

private theorem ec81416_4995_1_3337 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_494 (ec81416_4995_1_2658 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_494 (ec81416_4995_1_2297 i) (ec81416_4995_1_2658 D c i k) (ec81416_4995_1_3332 D c i k)

private theorem ec81416_4995_1_3338 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)) (ec81416_4995_1_2272 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1157 ec81416_4995_1_649) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3077 D c i k ec81416_4995_1_649 (ec81416_4995_1_2272 i) (ec81416_4995_1_2747 D c i k) (ec81416_4995_1_3331 D c i k)

private theorem ec81416_4995_1_3339 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_649 (ec81416_4995_1_2747 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_649 (ec81416_4995_1_2272 i) (ec81416_4995_1_2747 D c i k) (ec81416_4995_1_3331 D c i k)

private theorem ec81416_4995_1_3341 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_794 (ec81416_4995_1_2957 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_794 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2957 D c i k) (ec81416_4995_1_3330 D c i k)

private theorem ec81416_4995_1_3342 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_386 (ec81416_4995_1_2586 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_386 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2586 i k) (ec81416_4995_1_3337 D c i k)

private theorem ec81416_4995_1_3344 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_561 (ec81416_4995_1_2721 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_561 (ec81416_4995_1_2279 i) (ec81416_4995_1_2721 D c i k) (ec81416_4995_1_3339 D c i k)

private theorem ec81416_4995_1_3347 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_784 (ec81416_4995_1_2911 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_784 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2911 D c i k) (ec81416_4995_1_3341 D c i k)

private theorem ec81416_4995_1_3349 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_189 (ec81416_4995_1_2398 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_189 (ec81416_4995_1_2281 i) (ec81416_4995_1_2398 i k) (ec81416_4995_1_3342 D c i k)

private theorem ec81416_4995_1_3350 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_435 (ec81416_4995_1_2647 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_435 (ec81416_4995_1_2297 i) (ec81416_4995_1_2647 D c i k) (ec81416_4995_1_3344 D c i k)

private theorem ec81416_4995_1_3352 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_150 (ec81416_4995_1_2347 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_150 ec81416_4995_1_763 (ec81416_4995_1_2347 i k) (ec81416_4995_1_3349 D c i k)

private theorem ec81416_4995_1_3355 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_314 (ec81416_4995_1_2577 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_314 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2577 i k) (ec81416_4995_1_3350 D c i k)

private theorem ec81416_4995_1_3356 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_746 (ec81416_4995_1_2868 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_746 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2868 D c i k) (ec81416_4995_1_3347 D c i k)

private theorem ec81416_4995_1_3358 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec81416_4995_1_763) (Nat.mul (nat_lit 1) ec81416_4995_1_1216) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3064 D c i k ec81416_4995_1_763 ec81416_4995_1_1216 (nat_lit 1) (ec81416_4995_1_3055 D c i k ec81416_4995_1_150 ec81416_4995_1_763 (ec81416_4995_1_2347 i k) (ec81416_4995_1_3349 D c i k))

private theorem ec81416_4995_1_3359 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_46 ec81416_4995_1_461 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3054 D c i k ec81416_4995_1_46 (ec81416_4995_1_2276 i k) ec81416_4995_1_461 (ec81416_4995_1_3352 D c i k)

private theorem ec81416_4995_1_3360 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (Nat.add ec81416_4995_1_551 ec81416_4995_1_1408) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) (nat_lit 0) (ec81416_4995_1_283 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2601 i k)) (ec81416_4995_1_2615 i k (nat_lit 1) (ec81416_4995_1_2353 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_4995_1_2960 i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2626 i k ec81416_4995_1_551 ec81416_4995_1_1408 Bool.false Bool.true (ec81416_4995_1_2633 i k ec81416_4995_1_273 (nat_lit 0) ec81416_4995_1_514 (ec81416_4995_1_2630 i k) (ec81416_4995_1_2616 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)) ec81416_4995_1_524) (ec81416_4995_1_2626 i k ec81416_4995_1_717 ec81416_4995_1_1119 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2601 i k) ec81416_4995_1_648 Bool.false (nat_lit 63) (ec81416_4995_1_2633 i k ec81416_4995_1_763 (nat_lit 0) ec81416_4995_1_601 (ec81416_4995_1_2630 i k) (ec81416_4995_1_2616 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)) ec81416_4995_1_2206)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2601 i k) ec81416_4995_1_1008 (ec81416_4995_1_2353 i k) ec81416_4995_1_910 ec81416_4995_1_382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2601 i k) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_478 ec81416_4995_1_635 (ec81416_4995_1_2615 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2601 i k) ec81416_4995_1_763 ec81416_4995_1_553 (nat_lit 64) (ec81416_4995_1_2615 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)))) (ec81416_4995_1_2616 i k (nat_lit 1) (ec81416_4995_1_2353 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_4995_1_2960 i k)) (ec81416_4995_1_92 (nat_lit 64) (nat_lit 0) ec81416_4995_1_153 (ec81416_4995_1_2321 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) (Nat.add ec81416_4995_1_733 ec81416_4995_1_531) ec81416_4995_1_261 (ec81416_4995_1_2321 i k) (Nat.mul (nat_lit 18446744073709551616) ec81416_4995_1_227) (ec81416_4995_1_168 ec81416_4995_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2424 i k) ec81416_4995_1_153 ec81416_4995_1_227 (nat_lit 18446744073709551616) (ec81416_4995_1_2775 i k)) (ec81416_4995_1_2439 i k ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2424 i k) ec81416_4995_1_733 ec81416_4995_1_531 Bool.true Bool.true (ec81416_4995_1_2441 i k ec81416_4995_1_262 (ec81416_4995_1_2321 i k) ec81416_4995_1_372 ec81416_4995_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2424 i k) ec81416_4995_1_153 ec81416_4995_1_230 (nat_lit 368934881474191032320) (ec81416_4995_1_2439 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284)) (ec81416_4995_1_2725 i k))) (ec81416_4995_1_2419 i k ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (Nat.add ec81416_4995_1_871 ec81416_4995_1_887) ec81416_4995_1_262 (ec81416_4995_1_2321 i k) (Nat.mul (nat_lit 368934881474191032320) ec81416_4995_1_391) (ec81416_4995_1_279 ec81416_4995_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2597 i k) ec81416_4995_1_153 ec81416_4995_1_391 (nat_lit 368934881474191032320) (ec81416_4995_1_2591 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec81416_4995_1_2929 i k))) (ec81416_4995_1_2588 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2597 i k) ec81416_4995_1_871 ec81416_4995_1_887 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2597 i k) ec81416_4995_1_801 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2597 i k) ec81416_4995_1_261 (ec81416_4995_1_2276 i k) ec81416_4995_1_443 ec81416_4995_1_523 (ec81416_4995_1_2612 i k ec81416_4995_1_153 ec81416_4995_1_306 (nat_lit 18446744073709551616) (ec81416_4995_1_2588 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec81416_4995_1_2929 i k))) (ec81416_4995_1_2591 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4995_1_261 (ec81416_4995_1_2272 i) (ec81416_4995_1_2276 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2272 i) ec81416_4995_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2272 i) ec81416_4995_1_261) (ec81416_4995_1_2299 i) ec81416_4995_1_1008 (ec81416_4995_1_159 (ec81416_4995_1_2272 i) ec81416_4995_1_153 (ec81416_4995_1_2756 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (Nat.add ec81416_4995_1_1380 ec81416_4995_1_1354) ec81416_4995_1_1008 (ec81416_4995_1_2299 i) (Nat.add ec81416_4995_1_578 ec81416_4995_1_705) (ec81416_4995_1_393 ec81416_4995_1_242) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2417 i) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_578 ec81416_4995_1_705 (ec81416_4995_1_2415 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)) (ec81416_4995_1_2432 i ec81416_4995_1_763 ec81416_4995_1_627 (nat_lit 64) (ec81416_4995_1_2415 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i)))) (ec81416_4995_1_2404 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)) (nat_lit 9) ((by decide +kernel)) (ec81416_4995_1_2428 i ec81416_4995_1_1380 ec81416_4995_1_1354 Bool.true Bool.true (ec81416_4995_1_2428 i ec81416_4995_1_720 ec81416_4995_1_1052 Bool.false Bool.true (ec81416_4995_1_2436 i ec81416_4995_1_656 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2417 i) ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_580 (nat_lit 0) (ec81416_4995_1_2404 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2417 i)) ec81416_4995_1_529)) (ec81416_4995_1_2436 i ec81416_4995_1_974 Bool.true (nat_lit 63) (ec81416_4995_1_2435 i ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_697 ec81416_4995_1_560 (ec81416_4995_1_2427 i ec81416_4995_1_763 ec81416_4995_1_621 (nat_lit 10) (ec81416_4995_1_2404 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i))) (ec81416_4995_1_2432 i ec81416_4995_1_153 ec81416_4995_1_415 (nat_lit 7) (ec81416_4995_1_2897 i)) ec81416_4995_1_2203))) (ec81416_4995_1_2428 i ec81416_4995_1_1048 ec81416_4995_1_671 Bool.true Bool.true (ec81416_4995_1_2436 i ec81416_4995_1_1005 Bool.true (nat_lit 9) (ec81416_4995_1_2435 i ec81416_4995_1_256 (ec81416_4995_1_2299 i) ec81416_4995_1_614 ec81416_4995_1_694 (ec81416_4995_1_2427 i ec81416_4995_1_153 ec81416_4995_1_511 (nat_lit 2097152) (ec81416_4995_1_2404 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4995_1_2812 i))) (ec81416_4995_1_2415 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)) (ec81416_4995_1_3091 D c i genericMarker))) (ec81416_4995_1_2436 i ec81416_4995_1_613 Bool.true (nat_lit 20971071) (ec81416_4995_1_2435 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2417 i)) (ec81416_4995_1_2897 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))) (ec81416_4995_1_2257 i (ec81416_4995_1_2259 i k) (ec81416_4995_1_2728 D c i genericMarker) (ec81416_4995_1_312 (ec81416_4995_1_2409 i k) (Nat.add ec81416_4995_1_1079 ec81416_4995_1_516) (ec81416_4995_1_2245 i) (ec81416_4995_1_2259 i k) ec81416_4995_1_432 ec81416_4995_1_588 (ec81416_4995_1_2806 i k) (ec81416_4995_1_2740 i k) (nat_lit 0) ((by decide +kernel)) Bool.false (ec81416_4995_1_2450 i k ec81416_4995_1_1079 ec81416_4995_1_516 Bool.false Bool.false (ec81416_4995_1_3149 i k) (ec81416_4995_1_2445 i k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_353 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2429 i k) k ec81416_4995_1_353 (ec81416_4995_1_2873 i k)) (ec81416_4995_1_2444 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) (Nat.add ec81416_4995_1_712 ec81416_4995_1_315) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_151 ec81416_4995_1_52) (nat_lit 0) (ec81416_4995_1_2289 k ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)) (ec81416_4995_1_2315 k) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2303 k) ec81416_4995_1_712 ec81416_4995_1_315 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2303 k) ec81416_4995_1_153 k ec81416_4995_1_197 ec81416_4995_1_355 (ec81416_4995_1_2289 k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec81416_4995_1_2478 k)) (ec81416_4995_1_2296 k ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)) a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2303 k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_215 (ec81416_4995_1_2315 k) (ec81416_4995_1_2296 k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec81416_4995_1_2478 k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2597 i k) (ec81416_4995_1_2320 i k) (ec81416_4995_1_2321 i k) ec81416_4995_1_604 ec81416_4995_1_545 (ec81416_4995_1_2612 i k (ec81416_4995_1_2276 i k) ec81416_4995_1_454 (nat_lit 20) (ec81416_4995_1_2588 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k))) (ec81416_4995_1_2591 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)) (ec81416_4995_1_2376 i k))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2424 i k) ec81416_4995_1_303 Bool.true (nat_lit 350488137400481480703) (ec81416_4995_1_2441 i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2424 i k)) (ec81416_4995_1_2775 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

private theorem ec81416_4995_1_3361 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2353 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2353 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2353 i k)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) (ec81416_4995_1_3360 D c i genericMarker k a))

private theorem ec81416_4995_1_3362 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_228 (ec81416_4995_1_2411 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_228 (ec81416_4995_1_2281 i) (ec81416_4995_1_2411 i k) (ec81416_4995_1_3355 D c i k)

private theorem ec81416_4995_1_3365 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1105 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3055 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37138193799863778771085556760)) (ec81416_4995_1_3359 D c i k)

private theorem ec81416_4995_1_3366 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_676 (ec81416_4995_1_2818 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_676 (ec81416_4995_1_2272 i) (ec81416_4995_1_2818 D c i k) (ec81416_4995_1_3356 D c i k)

private theorem ec81416_4995_1_3367 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_110 (ec81416_4995_1_2341 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_110 ec81416_4995_1_763 (ec81416_4995_1_2341 i k) (ec81416_4995_1_3362 D c i k)

private theorem ec81416_4995_1_3370 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_636 (ec81416_4995_1_2797 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_636 (ec81416_4995_1_2265 i) (ec81416_4995_1_2797 D c i k) (ec81416_4995_1_3366 D c i k)

private theorem ec81416_4995_1_3371 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec81416_4995_1_763) (Nat.mul (nat_lit 1) ec81416_4995_1_1232) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3078 D c i k ec81416_4995_1_763 ec81416_4995_1_1232 (nat_lit 1) (ec81416_4995_1_3077 D c i k ec81416_4995_1_110 ec81416_4995_1_763 (ec81416_4995_1_2341 i k) (ec81416_4995_1_3362 D c i k))

private theorem ec81416_4995_1_3372 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_36 ec81416_4995_1_474 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3075 D c i k ec81416_4995_1_36 (ec81416_4995_1_2276 i k) ec81416_4995_1_474 (ec81416_4995_1_3367 D c i k)

private theorem ec81416_4995_1_3373 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1157 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3077 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19652296647915885970666037048)) (ec81416_4995_1_3372 D c i k)

private theorem ec81416_4995_1_3374 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_591 (ec81416_4995_1_2761 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_591 (ec81416_4995_1_2279 i) (ec81416_4995_1_2761 D c i k) (ec81416_4995_1_3370 D c i k)

private theorem ec81416_4995_1_3377 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_491 (ec81416_4995_1_2738 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_491 (ec81416_4995_1_2297 i) (ec81416_4995_1_2738 D c i k) (ec81416_4995_1_3374 D c i k)

private theorem ec81416_4995_1_3380 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_389 (ec81416_4995_1_2714 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_389 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2714 D c i k) (ec81416_4995_1_3377 D c i k)

private theorem ec81416_4995_1_3383 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_183 (ec81416_4995_1_2542 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_183 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2542 c i k) (ec81416_4995_1_3380 D c i k)

private theorem ec81416_4995_1_3384 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (ec81416_4995_1_2399 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1208 ec81416_4995_1_183) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3094 D c i k ec81416_4995_1_183 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2542 c i k) (ec81416_4995_1_3380 D c i k)

private theorem ec81416_4995_1_3387 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_114 (ec81416_4995_1_2392 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_114 (ec81416_4995_1_2281 i) (ec81416_4995_1_2392 c i k) (ec81416_4995_1_3383 D c i k)

private theorem ec81416_4995_1_3390 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_55 ec81416_4995_1_497 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_55 (ec81416_4995_1_2316 c i k) ec81416_4995_1_497 (ec81416_4995_1_3387 D c i k)

private theorem ec81416_4995_1_3395 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1208 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3094 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650599933081496592238772516)) (ec81416_4995_1_3390 D c i k)

private theorem ec81416_4995_1_3398 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_153) (Nat.mul (nat_lit 1048576) ec81416_4995_1_1245) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3101 D c i k ec81416_4995_1_153 ec81416_4995_1_1245 (nat_lit 1048576) (ec81416_4995_1_3395 D c i k)

private theorem ec81416_4995_1_3399 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_255 (ec81416_4995_1_2366 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (Nat.add ec81416_4995_1_1097 ec81416_4995_1_1700) ec81416_4995_1_255 (ec81416_4995_1_2366 i) (Nat.mul (nat_lit 10485753) ec81416_4995_1_572) (Nat.mul (nat_lit 5) ec81416_4995_1_462) (ec81416_4995_1_2716 i (nat_lit 10485753) (ec81416_4995_1_3142 i)) (ec81416_4995_1_2706 i (ec81416_4995_1_2335 i) ec81416_4995_1_462 (nat_lit 5) (ec81416_4995_1_2700 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i))) (nat_lit 19) ((by decide +kernel)) (ec81416_4995_1_2709 i ec81416_4995_1_1097 ec81416_4995_1_1700 Bool.true Bool.true (ec81416_4995_1_2708 i ec81416_4995_1_1026 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_281 (ec81416_4995_1_2337 i) ec81416_4995_1_664 ec81416_4995_1_699 (ec81416_4995_1_2706 i ec81416_4995_1_153 ec81416_4995_1_595 (nat_lit 20971513) (ec81416_4995_1_2700 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i))) (ec81416_4995_1_2707 i (ec81416_4995_1_2314 i) ec81416_4995_1_663 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (Nat.add ec81416_4995_1_845 ec81416_4995_1_914) ec81416_4995_1_281 (ec81416_4995_1_2337 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_373) (Nat.mul (nat_lit 10) ec81416_4995_1_609) (ec81416_4995_1_2639 i ec81416_4995_1_153 ec81416_4995_1_373 (nat_lit 20971513) (ec81416_4995_1_2618 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2635 i (ec81416_4995_1_2314 i) ec81416_4995_1_609 (nat_lit 10) (ec81416_4995_1_2631 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2621 i) ec81416_4995_1_845 ec81416_4995_1_914 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2621 i) ec81416_4995_1_281 (ec81416_4995_1_2339 i) ec81416_4995_1_463 ec81416_4995_1_550 (ec81416_4995_1_2635 i ec81416_4995_1_153 ec81416_4995_1_323 (nat_lit 20971513) (ec81416_4995_1_2631 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2639 i (ec81416_4995_1_2311 i) ec81416_4995_1_425 (nat_lit 10) (ec81416_4995_1_2618 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (Nat.add ec81416_4995_1_1053 ec81416_4995_1_1665) ec81416_4995_1_281 (ec81416_4995_1_2339 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_445) (Nat.mul (nat_lit 10) ec81416_4995_1_600) (ec81416_4995_1_2673 i (nat_lit 20971513) (ec81416_4995_1_3104 i)) (ec81416_4995_1_2662 i (ec81416_4995_1_2311 i) ec81416_4995_1_600 (nat_lit 10) (ec81416_4995_1_2652 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2667 i ec81416_4995_1_1053 ec81416_4995_1_1665 Bool.true Bool.true (ec81416_4995_1_2665 i ec81416_4995_1_970 Bool.true (nat_lit 9) (ec81416_4995_1_2666 i ec81416_4995_1_256 (ec81416_4995_1_2295 i) ec81416_4995_1_586 ec81416_4995_1_711 (ec81416_4995_1_2662 i ec81416_4995_1_153 ec81416_4995_1_449 (nat_lit 2097152) (ec81416_4995_1_2652 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i))) (ec81416_4995_1_2646 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4995_1_256 (ec81416_4995_1_2299 i) (ec81416_4995_1_2295 i) (ec81416_4995_1_3091 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2295 i) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) (ec81416_4995_1_2789 D c i genericMarker)))))) (ec81416_4995_1_2667 i ec81416_4995_1_968 ec81416_4995_1_1332 Bool.true Bool.false (ec81416_4995_1_2666 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_594 ec81416_4995_1_708 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2656 i) ec81416_4995_1_288 ec81416_4995_1_594 (ec81416_4995_1_2673 i (nat_lit 7) (ec81416_4995_1_3104 i))) (ec81416_4995_1_2664 i ec81416_4995_1_90 ec81416_4995_1_662 (nat_lit 10) (ec81416_4995_1_2646 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) ec81416_4995_1_2215) (ec81416_4995_1_2665 i ec81416_4995_1_1291 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2295 i) ec81416_4995_1_90) (ec81416_4995_1_2311 i) ec81416_4995_1_1035 ec81416_4995_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2656 i) (ec81416_4995_1_2295 i) ec81416_4995_1_90 ec81416_4995_1_701 ec81416_4995_1_660 (ec81416_4995_1_2652 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (ec81416_4995_1_2652 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) (ec81416_4995_1_2646 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2344 i) ((by decide +kernel))).1 (ec81416_4995_1_2971 D c i genericMarker)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2621 i) ec81416_4995_1_854 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2621 i) (ec81416_4995_1_2311 i) (ec81416_4995_1_2314 i) ec81416_4995_1_420 ec81416_4995_1_606 (ec81416_4995_1_2631 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i)) (ec81416_4995_1_2618 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2281 i) (ec81416_4995_1_2279 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2821 i) (ec81416_4995_1_2393 i))))))))) (ec81416_4995_1_2709 i ec81416_4995_1_1137 ec81416_4995_1_1299 Bool.true Bool.false (ec81416_4995_1_2708 i ec81416_4995_1_1058 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_632 ec81416_4995_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2693 i) ec81416_4995_1_288 ec81416_4995_1_632 (ec81416_4995_1_2716 i (nat_lit 7) (ec81416_4995_1_3142 i))) (ec81416_4995_1_2707 i ec81416_4995_1_90 ec81416_4995_1_678 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) ec81416_4995_1_2215)) (ec81416_4995_1_2708 i ec81416_4995_1_1252 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2314 i) ec81416_4995_1_90) (ec81416_4995_1_2335 i) ec81416_4995_1_1025 ec81416_4995_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2693 i) (ec81416_4995_1_2314 i) ec81416_4995_1_90 ec81416_4995_1_650 ec81416_4995_1_681 (ec81416_4995_1_2700 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i)) (ec81416_4995_1_2700 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) (ec81416_4995_1_2704 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2302 i) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2372 i) ((by decide +kernel))).1 (ec81416_4995_1_3199 D c i genericMarker))))))

private theorem ec81416_4995_1_3407 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.mul (Nat.succ (nat_lit 524287)) ec81416_4995_1_1706) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3058 D c i k ec81416_4995_1_1706 Bool.true (nat_lit 524287) (ec81416_4995_1_3060 D c i k ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_1236 ec81416_4995_1_1194 (ec81416_4995_1_3061 D c i k ec81416_4995_1_763 ec81416_4995_1_1203 (nat_lit 100) (ec81416_4995_1_3057 D c i k ec81416_4995_1_150 ec81416_4995_1_763 (ec81416_4995_1_2347 i k) (ec81416_4995_1_3349 D c i k))) (ec81416_4995_1_3064 D c i k ec81416_4995_1_153 ec81416_4995_1_1146 (nat_lit 70) (ec81416_4995_1_3365 D c i k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec81416_4995_1_3408 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.add ec81416_4995_1_426 ec81416_4995_1_625) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2578 i) ec81416_4995_1_286 (ec81416_4995_1_2331 i) ec81416_4995_1_426 ec81416_4995_1_625 (ec81416_4995_1_2599 i ec81416_4995_1_153 ec81416_4995_1_335 (nat_lit 687189065728) (ec81416_4995_1_2581 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525884)) (ec81416_4995_1_2916 i))) (ec81416_4995_1_2587 i (ec81416_4995_1_2302 i) ec81416_4995_1_611 (nat_lit 5) (ec81416_4995_1_2582 i ec81416_4995_1_122 (ec81416_4995_1_2302 i) (ec81416_4995_1_2348 i) (ec81416_4995_1_2583 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) (Nat.add ec81416_4995_1_922 ec81416_4995_1_1196) ec81416_4995_1_286 (ec81416_4995_1_2331 i) (Nat.mul (nat_lit 687189065728) ec81416_4995_1_309) (Nat.mul (nat_lit 5) ec81416_4995_1_615) (ec81416_4995_1_2650 i (nat_lit 687189065728) (ec81416_4995_1_3014 i)) (ec81416_4995_1_2636 i (ec81416_4995_1_2302 i) ec81416_4995_1_615 (nat_lit 5) (ec81416_4995_1_2632 i ec81416_4995_1_117 (ec81416_4995_1_2302 i) (ec81416_4995_1_2395 i) (ec81416_4995_1_2624 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2627 i) ec81416_4995_1_922 ec81416_4995_1_1196 Bool.true Bool.true (ec81416_4995_1_2638 i ec81416_4995_1_865 Bool.true (nat_lit 65535) (ec81416_4995_1_2634 i ec81416_4995_1_255 (ec81416_4995_1_2366 i) ec81416_4995_1_509 ec81416_4995_1_579 (ec81416_4995_1_2636 i ec81416_4995_1_153 ec81416_4995_1_356 (nat_lit 10485753) (ec81416_4995_1_2632 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2748778545172)) (ec81416_4995_1_2955 i))) (ec81416_4995_1_2637 i (ec81416_4995_1_2335 i) ec81416_4995_1_520 (nat_lit 5) (ec81416_4995_1_2619 i ec81416_4995_1_71 (ec81416_4995_1_2335 i) ec81416_4995_1_439 (ec81416_4995_1_2825 i))) (ec81416_4995_1_3399 D c i genericMarker))) (ec81416_4995_1_2638 i ec81416_4995_1_1159 Bool.true (nat_lit 4) (ec81416_4995_1_2634 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4995_1_2335 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2302 i) ec81416_4995_1_292) ec81416_4995_1_585 ec81416_4995_1_835 (ec81416_4995_1_2636 i (ec81416_4995_1_2335 i) ec81416_4995_1_472 (nat_lit 65536) (ec81416_4995_1_2632 i ec81416_4995_1_71 (ec81416_4995_1_2335 i) ec81416_4995_1_439 (ec81416_4995_1_2825 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2627 i) (ec81416_4995_1_2302 i) ec81416_4995_1_292 ec81416_4995_1_565 ec81416_4995_1_428 (ec81416_4995_1_2619 i ec81416_4995_1_117 (ec81416_4995_1_2302 i) (ec81416_4995_1_2395 i) (ec81416_4995_1_2624 i)) (ec81416_4995_1_2650 i (nat_lit 1048576) (ec81416_4995_1_3014 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2302 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) (ec81416_4995_1_3249 D c i genericMarker)))))))

private theorem ec81416_4995_1_3411 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_898) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2598 i ec81416_4995_1_898 Bool.true (nat_lit 1) (ec81416_4995_1_3408 D c i genericMarker)

private theorem ec81416_4995_1_3412 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) ec81416_4995_1_958 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.add ec81416_4995_1_962 ec81416_4995_1_958) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2578 i) ec81416_4995_1_962 ec81416_4995_1_958 Bool.true Bool.false (ec81416_4995_1_3411 D c i genericMarker)

private theorem ec81416_4995_1_3413 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add ec81416_4995_1_1560 ec81416_4995_1_1803) (Bool.or Bool.true Bool.true) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2944 i k ec81416_4995_1_1560 ec81416_4995_1_1803 Bool.true Bool.true (ec81416_4995_1_2942 i k ec81416_4995_1_1523 Bool.true (nat_lit 127) (ec81416_4995_1_2941 i k ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_1096 ec81416_4995_1_985 (ec81416_4995_1_2946 i k ec81416_4995_1_763 ec81416_4995_1_1029 (nat_lit 100) (ec81416_4995_1_2937 i k ec81416_4995_1_210 ec81416_4995_1_763 (ec81416_4995_1_2569 i k) (ec81416_4995_1_3265 i k))) (ec81416_4995_1_2945 i k ec81416_4995_1_153 ec81416_4995_1_936 (nat_lit 70) (ec81416_4995_1_3282 i k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec81416_4995_1_2944 i k ec81416_4995_1_1050 ec81416_4995_1_1582 Bool.true Bool.false (ec81416_4995_1_2942 i k ec81416_4995_1_1003 Bool.true (nat_lit 11617021547859327225683199) (ec81416_4995_1_2941 i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_936 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2931 i k)) (ec81416_4995_1_3282 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec81416_4995_1_2942 i k ec81416_4995_1_1544 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2931 i k) (ec81416_4995_1_2258 k) (ec81416_4995_1_2252 k) ec81416_4995_1_1115 ec81416_4995_1_999 (ec81416_4995_1_2946 i k (ec81416_4995_1_2235 k) ec81416_4995_1_1094 (nat_lit 2) (ec81416_4995_1_2937 i k ec81416_4995_1_313 (ec81416_4995_1_2235 k) (ec81416_4995_1_2623 i k) (ec81416_4995_1_3252 i k))) (ec81416_4995_1_2934 i k ec81416_4995_1_142 (ec81416_4995_1_2252 k) (ec81416_4995_1_2420 i k) (ec81416_4995_1_3269 i k)) (ec81416_4995_1_2304 k))))

private theorem ec81416_4995_1_3414 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2349 i) (ec81416_4995_1_2319 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1693 ec81416_4995_1_1892) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2349 i) (ec81416_4995_1_2319 i) ec81416_4995_1_1693 ec81416_4995_1_1892 (ec81416_4995_1_3098 D c i k (ec81416_4995_1_2307 i) ec81416_4995_1_1679 (nat_lit 65536) (ec81416_4995_1_3222 D c i k)) (ec81416_4995_1_3099 D c i k (ec81416_4995_1_2278 i) ec81416_4995_1_292 ec81416_4995_1_1657 ec81416_4995_1_1278 (ec81416_4995_1_3094 D c i k ec81416_4995_1_1104 (ec81416_4995_1_2278 i) (ec81416_4995_1_3045 D c i k) (ec81416_4995_1_3221 D c i k)) (ec81416_4995_1_3398 D c i k))

private theorem ec81416_4995_1_3415 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1693 ec81416_4995_1_1892) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3414 D c i k (ec81416_4995_1_2563 i)

private theorem ec81416_4995_1_3418 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1460 ec81416_4995_1_1447) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2272 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1460 ec81416_4995_1_1447 (ec81416_4995_1_3095 D c i k ec81416_4995_1_676 (ec81416_4995_1_2272 i) (ec81416_4995_1_2818 D c i k) (ec81416_4995_1_3356 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_636 (ec81416_4995_1_2265 i) (ec81416_4995_1_2797 D c i k) (ec81416_4995_1_3366 D c i k))

private theorem ec81416_4995_1_3420 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) ec81416_4995_1_1950 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1728 ec81416_4995_1_1950) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_1728 ec81416_4995_1_1950 Bool.true Bool.false (ec81416_4995_1_3407 D c i k)

private theorem ec81416_4995_1_3421 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) ec81416_4995_1_2099 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add ec81416_4995_1_2017 ec81416_4995_1_2099) (Bool.or Bool.true Bool.false) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2944 i k ec81416_4995_1_2017 ec81416_4995_1_2099 Bool.true Bool.false (ec81416_4995_1_3413 i k)

private theorem ec81416_4995_1_3422 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1460 ec81416_4995_1_1447) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3418 D c i k (ec81416_4995_1_2789 D c i genericMarker)

private theorem ec81416_4995_1_3425 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2059) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_2059 Bool.true (nat_lit 15) (ec81416_4995_1_3415 D c i k)

private theorem ec81416_4995_1_3426 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.add ec81416_4995_1_962 ec81416_4995_1_958) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3412 D c i genericMarker (ec81416_4995_1_2598 i ec81416_4995_1_883 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2578 i) (ec81416_4995_1_2324 i) (ec81416_4995_1_2281 i) ec81416_4995_1_657 ec81416_4995_1_419 (ec81416_4995_1_2599 i (ec81416_4995_1_2302 i) ec81416_4995_1_544 (nat_lit 2) (ec81416_4995_1_2581 i ec81416_4995_1_122 (ec81416_4995_1_2302 i) (ec81416_4995_1_2348 i) (ec81416_4995_1_2583 i))) (ec81416_4995_1_2582 i ec81416_4995_1_49 (ec81416_4995_1_2281 i) ec81416_4995_1_505 (ec81416_4995_1_2802 i)) (ec81416_4995_1_2651 i)))

private theorem ec81416_4995_1_3427 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2084 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1867 ec81416_4995_1_2084) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1867 ec81416_4995_1_2084 Bool.false Bool.true (ec81416_4995_1_3422 D c i genericMarker k)

private theorem ec81416_4995_1_3429 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2302 i) ec81416_4995_1_261 → False :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2302 i) ec81416_4995_1_261) (ec81416_4995_1_2335 i) ec81416_4995_1_1008 (ec81416_4995_1_159 (ec81416_4995_1_2302 i) ec81416_4995_1_153 (ec81416_4995_1_3249 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) (Nat.add ec81416_4995_1_1444 ec81416_4995_1_1352) ec81416_4995_1_1008 (ec81416_4995_1_2335 i) (Nat.add ec81416_4995_1_644 ec81416_4995_1_721) (ec81416_4995_1_408 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2645 i) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_644 ec81416_4995_1_721 (ec81416_4995_1_2643 i ec81416_4995_1_137 ec81416_4995_1_273 (ec81416_4995_1_2474 i) (ec81416_4995_1_2860 i)) (ec81416_4995_1_2659 i ec81416_4995_1_763 ec81416_4995_1_707 (nat_lit 64) (ec81416_4995_1_2643 i ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i) (ec81416_4995_1_2640 i)))) (ec81416_4995_1_2641 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419443320)) (ec81416_4995_1_3065 i)) (nat_lit 49) ((by decide +kernel)) (ec81416_4995_1_2660 i ec81416_4995_1_1444 ec81416_4995_1_1352 Bool.true Bool.true (ec81416_4995_1_2660 i ec81416_4995_1_753 ec81416_4995_1_1133 Bool.false Bool.true (ec81416_4995_1_2654 i ec81416_4995_1_693 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2645 i) ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_623 (nat_lit 0) (ec81416_4995_1_2641 i ec81416_4995_1_137 ec81416_4995_1_273 (ec81416_4995_1_2474 i) (ec81416_4995_1_2860 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2645 i)) ec81416_4995_1_529)) (ec81416_4995_1_2654 i ec81416_4995_1_1069 Bool.true (nat_lit 319) (ec81416_4995_1_2649 i ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_723 ec81416_4995_1_647 (ec81416_4995_1_2648 i ec81416_4995_1_763 ec81416_4995_1_680 (nat_lit 10) (ec81416_4995_1_2641 i ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i) (ec81416_4995_1_2640 i))) (ec81416_4995_1_2659 i ec81416_4995_1_153 ec81416_4995_1_532 (nat_lit 7) (ec81416_4995_1_3066 i)) ec81416_4995_1_2203))) (ec81416_4995_1_2660 i ec81416_4995_1_1009 ec81416_4995_1_718 Bool.true Bool.true (ec81416_4995_1_2654 i ec81416_4995_1_950 Bool.true (nat_lit 9) (ec81416_4995_1_2649 i ec81416_4995_1_255 (ec81416_4995_1_2366 i) ec81416_4995_1_669 ec81416_4995_1_556 (ec81416_4995_1_2648 i ec81416_4995_1_153 ec81416_4995_1_592 (nat_lit 10485753) (ec81416_4995_1_2641 i ec81416_4995_1_24 ec81416_4995_1_153 (ec81416_4995_1_2402 i) (ec81416_4995_1_2979 i))) (ec81416_4995_1_2659 i (ec81416_4995_1_2335 i) ec81416_4995_1_495 (nat_lit 5) (ec81416_4995_1_2643 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419443320)) (ec81416_4995_1_3065 i))) (ec81416_4995_1_3399 D c i genericMarker))) (ec81416_4995_1_2654 i ec81416_4995_1_634 Bool.true (nat_lit 104855289) (ec81416_4995_1_2649 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2645 i)) (ec81416_4995_1_3066 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

private theorem ec81416_4995_1_3430 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_261 (ec81416_4995_1_2302 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2302 i) ec81416_4995_1_261 (ec81416_4995_1_3429 D c i genericMarker)

private theorem ec81416_4995_1_3439 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_257 (ec81416_4995_1_2308 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) (Nat.add ec81416_4995_1_962 ec81416_4995_1_958) ec81416_4995_1_257 (ec81416_4995_1_2308 i) (Nat.mul (nat_lit 1374378131456) ec81416_4995_1_330) (Nat.mul (nat_lit 5) ec81416_4995_1_453) (ec81416_4995_1_2587 i ec81416_4995_1_153 ec81416_4995_1_330 (nat_lit 1374378131456) (ec81416_4995_1_2582 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525884)) (ec81416_4995_1_2916 i))) (ec81416_4995_1_2599 i (ec81416_4995_1_2281 i) ec81416_4995_1_453 (nat_lit 5) (ec81416_4995_1_2581 i ec81416_4995_1_49 (ec81416_4995_1_2281 i) ec81416_4995_1_505 (ec81416_4995_1_2802 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3426 D c i genericMarker)

private theorem ec81416_4995_1_3440 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add ec81416_4995_1_1604 ec81416_4995_1_1737) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2884 D c i k ec81416_4995_1_1604 ec81416_4995_1_1737 Bool.false Bool.true (ec81416_4995_1_2885 D c i k ec81416_4995_1_1575 Bool.false (nat_lit 24) (ec81416_4995_1_2882 D c i k (ec81416_4995_1_245 D) (ec81416_4995_1_2230 D c) ec81416_4995_1_1037 ec81416_4995_1_1114 (ec81416_4995_1_2887 D c i k (ec81416_4995_1_174 D) ec81416_4995_1_973 (nat_lit 1048576) (ec81416_4995_1_2877 D c i k ec81416_4995_1_380 (ec81416_4995_1_174 D) (ec81416_4995_1_2690 D i k) (ec81416_4995_1_3205 D c i k))) (ec81416_4995_1_3176 D c i k) (ec81416_4995_1_2218 D c))) (ec81416_4995_1_2885 D c i k ec81416_4995_1_1724 Bool.true (nat_lit 399) (ec81416_4995_1_2881 D c i k (ec81416_4995_1_2412 i k) (ec81416_4995_1_2390 i k) ec81416_4995_1_1107 ec81416_4995_1_1335 (ec81416_4995_1_2887 D c i k (ec81416_4995_1_2383 i k) ec81416_4995_1_1087 (nat_lit 65536) (ec81416_4995_1_2877 D c i k ec81416_4995_1_597 (ec81416_4995_1_2383 i k) (ec81416_4995_1_2732 D i k) (ec81416_4995_1_3177 D c i k))) (ec81416_4995_1_2883 D c i k (ec81416_4995_1_2353 i k) ec81416_4995_1_292 ec81416_4995_1_832 ec81416_4995_1_858 (ec81416_4995_1_2879 D c i k ec81416_4995_1_3 (ec81416_4995_1_2353 i k) ec81416_4995_1_411 (ec81416_4995_1_3246 D c i k)) (ec81416_4995_1_2886 D c i k ec81416_4995_1_153 ec81416_4995_1_802 (nat_lit 1048576) (ec81416_4995_1_3259 D c i k))) (ec81416_4995_1_3361 D c i genericMarker k a)))

private theorem ec81416_4995_1_3441 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT ec81416_4995_1_805 ec81416_4995_1_272 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1266 ec81416_4995_1_1201) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3079 D c i k ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_1266 ec81416_4995_1_1201 (ec81416_4995_1_3084 D c i k ec81416_4995_1_763 ec81416_4995_1_1248 (nat_lit 100) (ec81416_4995_1_3073 D c i k ec81416_4995_1_110 ec81416_4995_1_763 (ec81416_4995_1_2341 i k) (ec81416_4995_1_3362 D c i k))) (ec81416_4995_1_3078 D c i k ec81416_4995_1_153 ec81416_4995_1_1170 (nat_lit 70) (ec81416_4995_1_3373 D c i k))

private theorem ec81416_4995_1_3442 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1266 ec81416_4995_1_1201) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3441 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec81416_4995_1_3445 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1439 ec81416_4995_1_1449) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_1439 ec81416_4995_1_1449 (ec81416_4995_1_3095 D c i k ec81416_4995_1_636 (ec81416_4995_1_2265 i) (ec81416_4995_1_2797 D c i k) (ec81416_4995_1_3366 D c i k)) (ec81416_4995_1_3101 D c i k (ec81416_4995_1_2279 i) ec81416_4995_1_1416 (nat_lit 2) (ec81416_4995_1_3094 D c i k ec81416_4995_1_591 (ec81416_4995_1_2279 i) (ec81416_4995_1_2761 D c i k) (ec81416_4995_1_3370 D c i k)))

private theorem ec81416_4995_1_3446 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1373 ec81416_4995_1_1463) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) ec81416_4995_1_1373 ec81416_4995_1_1463 (ec81416_4995_1_3095 D c i k ec81416_4995_1_389 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2714 D c i k) (ec81416_4995_1_3377 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_676 (ec81416_4995_1_2272 i) (ec81416_4995_1_2818 D c i k) (ec81416_4995_1_3356 D c i k))

private theorem ec81416_4995_1_3449 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1966 ec81416_4995_1_1975) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1966 ec81416_4995_1_1975 Bool.false Bool.false (ec81416_4995_1_3097 D c i k ec81416_4995_1_1958 Bool.false (nat_lit 15) (ec81416_4995_1_3102 D c i k (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) ec81416_4995_1_1651 ec81416_4995_1_1556 (ec81416_4995_1_3095 D c i k ec81416_4995_1_1104 (ec81416_4995_1_2278 i) (ec81416_4995_1_3045 D c i k) (ec81416_4995_1_3221 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_864 (ec81416_4995_1_2253 i) (ec81416_4995_1_2966 D c i k) (ec81416_4995_1_3322 D c i k)) (ec81416_4995_1_2263 i))) (ec81416_4995_1_3097 D c i k ec81416_4995_1_1967 Bool.false (nat_lit 524287) (ec81416_4995_1_3106 D c i k (ec81416_4995_1_2252 k) (ec81416_4995_1_2258 k) ec81416_4995_1_1600 ec81416_4995_1_1654 (ec81416_4995_1_3095 D c i k ec81416_4995_1_945 (ec81416_4995_1_2252 k) (ec81416_4995_1_3010 D c i k) (ec81416_4995_1_3303 D c i k)) (ec81416_4995_1_3101 D c i k (ec81416_4995_1_2235 k) ec81416_4995_1_1636 (nat_lit 2) (ec81416_4995_1_3094 D c i k ec81416_4995_1_1075 (ec81416_4995_1_2235 k) (ec81416_4995_1_3041 D c i k) (ec81416_4995_1_3258 D c i k))) (ec81416_4995_1_2304 k)))

private theorem ec81416_4995_1_3450 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1439 ec81416_4995_1_1449) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3445 D c i k (ec81416_4995_1_2629 i)

private theorem ec81416_4995_1_3451 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2476 i) (Nat.add ec81416_4995_1_434 ec81416_4995_1_566) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2476 i) ec81416_4995_1_257 (ec81416_4995_1_2308 i) ec81416_4995_1_434 ec81416_4995_1_566 (ec81416_4995_1_2490 i ec81416_4995_1_153 ec81416_4995_1_369 (nat_lit 1374378131456) (ec81416_4995_1_2483 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525864)) (ec81416_4995_1_2856 i))) (ec81416_4995_1_2502 i (ec81416_4995_1_2281 i) ec81416_4995_1_515 (nat_lit 5) (ec81416_4995_1_2484 i ec81416_4995_1_35 (ec81416_4995_1_2281 i) ec81416_4995_1_444 (ec81416_4995_1_2754 i))) (ec81416_4995_1_3439 D c i genericMarker)

private theorem ec81416_4995_1_3452 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1373 ec81416_4995_1_1463) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3446 D c i k (ec81416_4995_1_2727 D c i genericMarker)

private theorem ec81416_4995_1_3453 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2476 i) ec81416_4995_1_917 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2476 i) (Nat.add ec81416_4995_1_857 ec81416_4995_1_917) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2476 i) ec81416_4995_1_857 ec81416_4995_1_917 Bool.true Bool.false (ec81416_4995_1_3451 D c i genericMarker)

private theorem ec81416_4995_1_3454 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.mul (Nat.succ (nat_lit 104447)) ec81416_4995_1_1732) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3080 D c i k ec81416_4995_1_1732 Bool.true (nat_lit 104447) (ec81416_4995_1_3442 D c i k)

private theorem ec81416_4995_1_3460 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2223 c k) ec81416_4995_1_292) (Nat.add ec81416_4995_1_1514 ec81416_4995_1_1278) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3099 D c i k (ec81416_4995_1_2223 c k) ec81416_4995_1_292 ec81416_4995_1_1514 ec81416_4995_1_1278 (ec81416_4995_1_3094 D c i k ec81416_4995_1_794 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2957 D c i k) (ec81416_4995_1_3330 D c i k)) (ec81416_4995_1_3398 D c i k)

private theorem ec81416_4995_1_3463 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2126 ec81416_4995_1_2145) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2126 ec81416_4995_1_2145 Bool.false Bool.false (ec81416_4995_1_3449 D c i k)

private theorem ec81416_4995_1_3464 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_1906 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1851 ec81416_4995_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1851 ec81416_4995_1_1906 Bool.false Bool.false (ec81416_4995_1_3450 D c i k)

private theorem ec81416_4995_1_3465 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2144 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1836 ec81416_4995_1_2144) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1836 ec81416_4995_1_2144 Bool.true Bool.false (ec81416_4995_1_3452 D c i genericMarker k)

private theorem ec81416_4995_1_3466 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) ec81416_4995_1_1959 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1744 ec81416_4995_1_1959) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_1744 ec81416_4995_1_1959 Bool.true Bool.false (ec81416_4995_1_3454 D c i k)

private theorem ec81416_4995_1_3467 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1424 ec81416_4995_1_1401) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1424 ec81416_4995_1_1401 (ec81416_4995_1_3095 D c i k ec81416_4995_1_591 (ec81416_4995_1_2279 i) (ec81416_4995_1_2761 D c i k) (ec81416_4995_1_3370 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_491 (ec81416_4995_1_2297 i) (ec81416_4995_1_2738 D c i k) (ec81416_4995_1_3374 D c i k))

private theorem ec81416_4995_1_3469 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1424 ec81416_4995_1_1401) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3467 D c i k (ec81416_4995_1_2393 i)

private theorem ec81416_4995_1_3470 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2476 i) (Nat.add ec81416_4995_1_857 ec81416_4995_1_917) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3453 D c i genericMarker (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2476 i) ec81416_4995_1_833 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2476 i) (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) ec81416_4995_1_422 ec81416_4995_1_536 (ec81416_4995_1_2483 i ec81416_4995_1_35 (ec81416_4995_1_2281 i) ec81416_4995_1_444 (ec81416_4995_1_2754 i)) (ec81416_4995_1_2484 i ec81416_4995_1_126 (ec81416_4995_1_2297 i) (ec81416_4995_1_2310 i) (ec81416_4995_1_2467 i)) (ec81416_4995_1_2821 i)))

private theorem ec81416_4995_1_3476 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2276 i k) (ec81416_4995_1_2260 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1184 ec81416_4995_1_1820) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3060 D c i k (ec81416_4995_1_2276 i k) (ec81416_4995_1_2260 k) ec81416_4995_1_1184 ec81416_4995_1_1820 (ec81416_4995_1_3057 D c i k ec81416_4995_1_46 (ec81416_4995_1_2276 i k) ec81416_4995_1_461 (ec81416_4995_1_3352 D c i k)) (ec81416_4995_1_3063 D c i k (ec81416_4995_1_2235 k) ec81416_4995_1_827 ec81416_4995_1_1497 ec81416_4995_1_1233 (ec81416_4995_1_3055 D c i k ec81416_4995_1_881 (ec81416_4995_1_2235 k) (ec81416_4995_1_2953 D c i k) (ec81416_4995_1_3264 D c i k)) (ec81416_4995_1_3358 D c i k))

private theorem ec81416_4995_1_3477 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_1829) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_1829 Bool.false (nat_lit 1) (ec81416_4995_1_3469 D c i k)

private theorem ec81416_4995_1_3478 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_257 (ec81416_4995_1_2326 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_362 (ec81416_4995_1_2458 i) ec81416_4995_1_1386 ec81416_4995_1_257 (ec81416_4995_1_2326 i) ec81416_4995_1_431 ec81416_4995_1_638 (ec81416_4995_1_2502 i ec81416_4995_1_153 ec81416_4995_1_300 (nat_lit 1374378131456) (ec81416_4995_1_2484 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525864)) (ec81416_4995_1_2856 i))) (ec81416_4995_1_2490 i (ec81416_4995_1_2297 i) ec81416_4995_1_548 (nat_lit 5) (ec81416_4995_1_2483 i ec81416_4995_1_126 (ec81416_4995_1_2297 i) (ec81416_4995_1_2310 i) (ec81416_4995_1_2467 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3470 D c i genericMarker)

private theorem ec81416_4995_1_3482 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) (Nat.add ec81416_4995_1_736 ec81416_4995_1_831) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2781 c i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_736 ec81416_4995_1_831 (ec81416_4995_1_2783 c i k ec81416_4995_1_153 ec81416_4995_1_682 (nat_lit 18446744073709551616) (ec81416_4995_1_2772 c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699349008)) (ec81416_4995_1_3186 c i k))) (ec81416_4995_1_2773 c i k ec81416_4995_1_328 (ec81416_4995_1_2302 i) (ec81416_4995_1_2680 c i k) (ec81416_4995_1_3152 c i k)) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3483 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2466 i) (Nat.add ec81416_4995_1_434 ec81416_4995_1_566) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2466 i) ec81416_4995_1_257 (ec81416_4995_1_2326 i) ec81416_4995_1_434 ec81416_4995_1_566 (ec81416_4995_1_2489 i ec81416_4995_1_153 ec81416_4995_1_369 (nat_lit 1374378131456) (ec81416_4995_1_2479 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525864)) (ec81416_4995_1_2861 i))) (ec81416_4995_1_2503 i (ec81416_4995_1_2297 i) ec81416_4995_1_515 (nat_lit 5) (ec81416_4995_1_2481 i ec81416_4995_1_35 (ec81416_4995_1_2297 i) ec81416_4995_1_444 (ec81416_4995_1_2757 i))) (ec81416_4995_1_3478 D c i genericMarker)

private theorem ec81416_4995_1_3484 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2466 i) ec81416_4995_1_917 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2466 i) (Nat.add ec81416_4995_1_857 ec81416_4995_1_917) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2466 i) ec81416_4995_1_857 ec81416_4995_1_917 Bool.true Bool.false (ec81416_4995_1_3483 D c i genericMarker)

private theorem ec81416_4995_1_3485 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) (Nat.mul (Nat.succ (nat_lit 65535)) ec81416_4995_1_1247) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2780 c i k ec81416_4995_1_1247 Bool.true (nat_lit 65535) (ec81416_4995_1_3482 D c i genericMarker k)

private theorem ec81416_4995_1_3487 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2466 i) (Nat.add ec81416_4995_1_857 ec81416_4995_1_917) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3484 D c i genericMarker (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2466 i) ec81416_4995_1_833 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2466 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) ec81416_4995_1_422 ec81416_4995_1_536 (ec81416_4995_1_2479 i ec81416_4995_1_35 (ec81416_4995_1_2297 i) ec81416_4995_1_444 (ec81416_4995_1_2757 i)) (ec81416_4995_1_2481 i ec81416_4995_1_126 (ec81416_4995_1_2279 i) (ec81416_4995_1_2333 i) (ec81416_4995_1_2485 i)) (ec81416_4995_1_2393 i)))

private theorem ec81416_4995_1_3496 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1389 ec81416_4995_1_1327) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1389 ec81416_4995_1_1327 (ec81416_4995_1_3095 D c i k ec81416_4995_1_491 (ec81416_4995_1_2297 i) (ec81416_4995_1_2738 D c i k) (ec81416_4995_1_3374 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_114 (ec81416_4995_1_2281 i) (ec81416_4995_1_2392 c i k) (ec81416_4995_1_3383 D c i k))

private theorem ec81416_4995_1_3497 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1830 ec81416_4995_1_1876) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_1830 ec81416_4995_1_1876 Bool.false Bool.false (ec81416_4995_1_3058 D c i k ec81416_4995_1_1821 Bool.false (nat_lit 1310719) (ec81416_4995_1_3059 D c i k (ec81416_4995_1_2321 i k) (ec81416_4995_1_2320 i k) ec81416_4995_1_1525 ec81416_4995_1_1209 (ec81416_4995_1_3057 D c i k ec81416_4995_1_928 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2962 D c i k) (ec81416_4995_1_3241 D c i k)) (ec81416_4995_1_3064 D c i k (ec81416_4995_1_2276 i k) ec81416_4995_1_1188 (nat_lit 20) (ec81416_4995_1_3055 D c i k ec81416_4995_1_46 (ec81416_4995_1_2276 i k) ec81416_4995_1_461 (ec81416_4995_1_3352 D c i k))) (ec81416_4995_1_2376 i k))) (ec81416_4995_1_3058 D c i k ec81416_4995_1_1864 Bool.false (nat_lit 251658189) (ec81416_4995_1_3059 D c i k (ec81416_4995_1_2324 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1608 ec81416_4995_1_1242 (ec81416_4995_1_3061 D c i k (ec81416_4995_1_2302 i) ec81416_4995_1_1595 (nat_lit 2) (ec81416_4995_1_3057 D c i k ec81416_4995_1_1085 (ec81416_4995_1_2302 i) (ec81416_4995_1_3040 D c i k) (ec81416_4995_1_3053 D c i k))) (ec81416_4995_1_3055 D c i k ec81416_4995_1_189 (ec81416_4995_1_2281 i) (ec81416_4995_1_2398 i k) (ec81416_4995_1_3342 D c i k)) (ec81416_4995_1_2651 i)))

private theorem ec81416_4995_1_3498 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_257 (ec81416_4995_1_2306 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_362 (ec81416_4995_1_2460 i) ec81416_4995_1_1386 ec81416_4995_1_257 (ec81416_4995_1_2306 i) ec81416_4995_1_431 ec81416_4995_1_638 (ec81416_4995_1_2503 i ec81416_4995_1_153 ec81416_4995_1_300 (nat_lit 1374378131456) (ec81416_4995_1_2481 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525864)) (ec81416_4995_1_2861 i))) (ec81416_4995_1_2489 i (ec81416_4995_1_2279 i) ec81416_4995_1_548 (nat_lit 5) (ec81416_4995_1_2479 i ec81416_4995_1_126 (ec81416_4995_1_2279 i) (ec81416_4995_1_2333 i) (ec81416_4995_1_2485 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3487 D c i genericMarker)

private theorem ec81416_4995_1_3499 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1389 ec81416_4995_1_1327) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3496 D c i k (ec81416_4995_1_2821 i)

private theorem ec81416_4995_1_3510 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) ec81416_4995_1_2131 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_2082 ec81416_4995_1_2131) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_2082 ec81416_4995_1_2131 Bool.false Bool.false (ec81416_4995_1_3497 D c i k)

private theorem ec81416_4995_1_3515 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_1794) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_1794 Bool.false (nat_lit 1) (ec81416_4995_1_3499 D c i k)

private theorem ec81416_4995_1_3516 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2276 i k) (ec81416_4995_1_2260 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1202 ec81416_4995_1_1842) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3079 D c i k (ec81416_4995_1_2276 i k) (ec81416_4995_1_2260 k) ec81416_4995_1_1202 ec81416_4995_1_1842 (ec81416_4995_1_3073 D c i k ec81416_4995_1_36 (ec81416_4995_1_2276 i k) ec81416_4995_1_474 (ec81416_4995_1_3367 D c i k)) (ec81416_4995_1_3082 D c i k (ec81416_4995_1_2235 k) ec81416_4995_1_827 ec81416_4995_1_1554 ec81416_4995_1_1263 (ec81416_4995_1_3279 D c i k) (ec81416_4995_1_3371 D c i k))

private theorem ec81416_4995_1_3519 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) (Nat.add ec81416_4995_1_486 ec81416_4995_1_605) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2531 i) ec81416_4995_1_257 (ec81416_4995_1_2306 i) ec81416_4995_1_486 ec81416_4995_1_605 (ec81416_4995_1_2574 i ec81416_4995_1_153 ec81416_4995_1_318 (nat_lit 1374378131456) (ec81416_4995_1_2521 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051708)) (ec81416_4995_1_2904 i))) (ec81416_4995_1_2567 i (ec81416_4995_1_2279 i) ec81416_4995_1_513 (nat_lit 5) (ec81416_4995_1_2550 i ec81416_4995_1_30 (ec81416_4995_1_2279 i) ec81416_4995_1_421 (ec81416_4995_1_2784 i))) (ec81416_4995_1_3498 D c i genericMarker)

private theorem ec81416_4995_1_3520 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_852) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2575 i ec81416_4995_1_852 Bool.true (nat_lit 1) (ec81416_4995_1_3519 D c i genericMarker)

private theorem ec81416_4995_1_3521 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1728 ec81416_4995_1_1950) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3420 D c i k (ec81416_4995_1_3058 D c i k ec81416_4995_1_1942 Bool.false (nat_lit 26214399) (ec81416_4995_1_3059 D c i k (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2380 D i k) ec81416_4995_1_1541 ec81416_4995_1_1571 (ec81416_4995_1_3057 D c i k ec81416_4995_1_1006 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2978 D c i k) (ec81416_4995_1_3204 D c i k)) (ec81416_4995_1_3055 D c i k ec81416_4995_1_1014 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_3011 D c i k) (ec81416_4995_1_3173 D c i k)) (ec81416_4995_1_2377 D i k)))

private theorem ec81416_4995_1_3522 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) ec81416_4995_1_960 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) (Nat.add ec81416_4995_1_923 ec81416_4995_1_960) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2531 i) ec81416_4995_1_923 ec81416_4995_1_960 Bool.true Bool.false (ec81416_4995_1_3520 D c i genericMarker)

private theorem ec81416_4995_1_3526 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2426 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1334 ec81416_4995_1_1951) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3106 D c i k (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2426 D i k) ec81416_4995_1_1334 ec81416_4995_1_1951 (ec81416_4995_1_3095 D c i k ec81416_4995_1_183 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2542 c i k) (ec81416_4995_1_3380 D c i k)) (ec81416_4995_1_3099 D c i k (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2252 k) ec81416_4995_1_1576 ec81416_4995_1_1594 (ec81416_4995_1_3094 D c i k ec81416_4995_1_899 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2976 D c i k) (ec81416_4995_1_3313 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_945 (ec81416_4995_1_2252 k) (ec81416_4995_1_3010 D c i k) (ec81416_4995_1_3303 D c i k)))

private theorem ec81416_4995_1_3527 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_1903 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1811 ec81416_4995_1_1903) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1811 ec81416_4995_1_1903 Bool.false Bool.true (ec81416_4995_1_3515 D c i k)

private theorem ec81416_4995_1_3528 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1334 ec81416_4995_1_1951) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3526 D c i k (ec81416_4995_1_2401 D i k)

private theorem ec81416_4995_1_3530 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1927 ec81416_4995_1_1862) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_1927 ec81416_4995_1_1862 Bool.false Bool.false (ec81416_4995_1_3080 D c i k ec81416_4995_1_1914 Bool.false (nat_lit 20479) (ec81416_4995_1_3081 D c i k (ec81416_4995_1_2252 k) (ec81416_4995_1_2258 k) ec81416_4995_1_1482 ec81416_4995_1_1568 (ec81416_4995_1_3073 D c i k ec81416_4995_1_810 (ec81416_4995_1_2252 k) (ec81416_4995_1_2917 D c i k) (ec81416_4995_1_3302 D c i k)) (ec81416_4995_1_3078 D c i k (ec81416_4995_1_2235 k) ec81416_4995_1_1554 (nat_lit 2) (ec81416_4995_1_3279 D c i k)) (ec81416_4995_1_2304 k))) (ec81416_4995_1_3080 D c i k ec81416_4995_1_1843 Bool.false (nat_lit 260095) (ec81416_4995_1_3081 D c i k (ec81416_4995_1_2321 i k) (ec81416_4995_1_2320 i k) ec81416_4995_1_1565 ec81416_4995_1_1235 (ec81416_4995_1_3073 D c i k ec81416_4995_1_983 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2972 D c i k) (ec81416_4995_1_3247 D c i k)) (ec81416_4995_1_3078 D c i k (ec81416_4995_1_2276 i k) ec81416_4995_1_1215 (nat_lit 20) (ec81416_4995_1_3077 D c i k ec81416_4995_1_36 (ec81416_4995_1_2276 i k) ec81416_4995_1_474 (ec81416_4995_1_3367 D c i k))) (ec81416_4995_1_2376 i k)))

private theorem ec81416_4995_1_3531 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add ec81416_4995_1_1563 ec81416_4995_1_1998) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2884 D c i k ec81416_4995_1_1563 ec81416_4995_1_1998 Bool.false Bool.true (ec81416_4995_1_2885 D c i k ec81416_4995_1_1518 Bool.false (nat_lit 26213974) (ec81416_4995_1_2882 D c i k ec81416_4995_1_777 (ec81416_4995_1_2230 D c) ec81416_4995_1_940 ec81416_4995_1_1114 (ec81416_4995_1_2887 D c i k ec81416_4995_1_741 ec81416_4995_1_882 (nat_lit 1048576) (ec81416_4995_1_2877 D c i k ec81416_4995_1_108 ec81416_4995_1_741 (ec81416_4995_1_2418 i k) (ec81416_4995_1_3235 D c i k))) (ec81416_4995_1_3176 D c i k) (ec81416_4995_1_2219 D c))) (ec81416_4995_1_3440 D c i genericMarker k a)

private theorem ec81416_4995_1_3532 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) (Nat.add ec81416_4995_1_923 ec81416_4995_1_960) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3522 D c i genericMarker (ec81416_4995_1_2575 i ec81416_4995_1_907 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2531 i) (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) ec81416_4995_1_558 ec81416_4995_1_541 (ec81416_4995_1_2574 i (ec81416_4995_1_2279 i) ec81416_4995_1_456 (nat_lit 2) (ec81416_4995_1_2521 i ec81416_4995_1_30 (ec81416_4995_1_2279 i) ec81416_4995_1_421 (ec81416_4995_1_2784 i))) (ec81416_4995_1_2550 i ec81416_4995_1_136 (ec81416_4995_1_2265 i) (ec81416_4995_1_2346 i) (ec81416_4995_1_2552 i)) (ec81416_4995_1_2629 i)))

private theorem ec81416_4995_1_3533 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 524287)) ec81416_4995_1_2041) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_2041 Bool.false (nat_lit 524287) (ec81416_4995_1_3528 D c i k)

private theorem ec81416_4995_1_3534 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) ec81416_4995_1_2136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_2097 ec81416_4995_1_2136) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_2097 ec81416_4995_1_2136 Bool.false Bool.false (ec81416_4995_1_3530 D c i k)

private theorem ec81416_4995_1_3535 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2399 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1276 ec81416_4995_1_1348) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2399 D i k) ec81416_4995_1_1276 ec81416_4995_1_1348 (ec81416_4995_1_3095 D c i k ec81416_4995_1_55 (ec81416_4995_1_2316 c i k) ec81416_4995_1_497 (ec81416_4995_1_3387 D c i k)) (ec81416_4995_1_3384 D c i k)

private theorem ec81416_4995_1_3536 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add ec81416_4995_1_980 ec81416_4995_1_1305) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2941 i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_980 ec81416_4995_1_1305 (ec81416_4995_1_2946 i k ec81416_4995_1_153 ec81416_4995_1_951 (nat_lit 18446744073709551616) (ec81416_4995_1_2937 i k ec81416_4995_1_14 ec81416_4995_1_153 (ec81416_4995_1_2356 i k) (ec81416_4995_1_3273 i k))) (ec81416_4995_1_2934 i k ec81416_4995_1_791 (ec81416_4995_1_2302 i) (ec81416_4995_1_2894 i k) (ec81416_4995_1_2935 i k)) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3537 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) ec81416_4995_1_2128 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add ec81416_4995_1_2080 ec81416_4995_1_2128) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2884 D c i k ec81416_4995_1_2080 ec81416_4995_1_2128 Bool.true Bool.true (ec81416_4995_1_3531 D c i genericMarker k a)

private theorem ec81416_4995_1_3538 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.mul (Nat.succ (nat_lit 629759)) ec81416_4995_1_1661) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2942 i k ec81416_4995_1_1661 Bool.true (nat_lit 629759) (ec81416_4995_1_3536 D c i genericMarker k)

private theorem ec81416_4995_1_3539 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) ec81416_4995_1_2030 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add ec81416_4995_1_1680 ec81416_4995_1_2030) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2944 i k ec81416_4995_1_1680 ec81416_4995_1_2030 Bool.true Bool.true (ec81416_4995_1_3538 D c i genericMarker k)

private theorem ec81416_4995_1_3540 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_253 (ec81416_4995_1_2301 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) (Nat.add ec81416_4995_1_923 ec81416_4995_1_960) ec81416_4995_1_253 (ec81416_4995_1_2301 i) (Nat.mul (nat_lit 2748756262912) ec81416_4995_1_342) (Nat.mul (nat_lit 5) ec81416_4995_1_616) (ec81416_4995_1_2567 i ec81416_4995_1_153 ec81416_4995_1_342 (nat_lit 2748756262912) (ec81416_4995_1_2550 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051708)) (ec81416_4995_1_2904 i))) (ec81416_4995_1_2574 i (ec81416_4995_1_2265 i) ec81416_4995_1_616 (nat_lit 5) (ec81416_4995_1_2521 i ec81416_4995_1_136 (ec81416_4995_1_2265 i) (ec81416_4995_1_2346 i) (ec81416_4995_1_2552 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3532 D c i genericMarker)

private theorem ec81416_4995_1_3541 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2399 D i k) ec81416_4995_1_292) (Nat.add ec81416_4995_1_1348 ec81416_4995_1_1278) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3099 D c i k (ec81416_4995_1_2399 D i k) ec81416_4995_1_292 ec81416_4995_1_1348 ec81416_4995_1_1278 (ec81416_4995_1_3384 D c i k) (ec81416_4995_1_3398 D c i k)

private theorem ec81416_4995_1_3543 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1788 ec81416_4995_1_1223) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_1788 ec81416_4995_1_1223 Bool.true Bool.true (ec81416_4995_1_3058 D c i k ec81416_4995_1_1778 Bool.true (nat_lit 24) (ec81416_4995_1_3060 D c i k (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) ec81416_4995_1_1296 ec81416_4995_1_1370 (ec81416_4995_1_3057 D c i k ec81416_4995_1_386 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2586 i k) (ec81416_4995_1_3337 D c i k)) (ec81416_4995_1_3324 D c i k) (ec81416_4995_1_2727 D c i genericMarker))) (ec81416_4995_1_3058 D c i k ec81416_4995_1_1183 Bool.true (nat_lit 9284548449965944690751569919) (ec81416_4995_1_3060 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_3056 D c i k)) (ec81416_4995_1_3365 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_4995_1_3544 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2511 i) (Nat.add ec81416_4995_1_427 ec81416_4995_1_631) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2511 i) ec81416_4995_1_253 (ec81416_4995_1_2301 i) ec81416_4995_1_427 ec81416_4995_1_631 (ec81416_4995_1_2525 i ec81416_4995_1_153 ec81416_4995_1_364 (nat_lit 2748756262912) (ec81416_4995_1_2513 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051688)) (ec81416_4995_1_2872 i))) (ec81416_4995_1_2541 i (ec81416_4995_1_2265 i) ec81416_4995_1_607 (nat_lit 5) (ec81416_4995_1_2514 i ec81416_4995_1_106 (ec81416_4995_1_2265 i) (ec81416_4995_1_2330 i) (ec81416_4995_1_2517 i))) (ec81416_4995_1_3540 D c i genericMarker)

private theorem ec81416_4995_1_3545 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2511 i) ec81416_4995_1_913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2511 i) (Nat.add ec81416_4995_1_877 ec81416_4995_1_913) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2511 i) ec81416_4995_1_877 ec81416_4995_1_913 Bool.true Bool.false (ec81416_4995_1_3544 D c i genericMarker)

private theorem ec81416_4995_1_3547 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) ec81416_4995_1_2078 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1956 ec81416_4995_1_2078) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_1956 ec81416_4995_1_2078 Bool.true Bool.true (ec81416_4995_1_3543 D c i genericMarker k)

private theorem ec81416_4995_1_3554 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1744 ec81416_4995_1_1959) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3466 D c i k (ec81416_4995_1_3080 D c i k ec81416_4995_1_1955 Bool.false (nat_lit 5242879) (ec81416_4995_1_3081 D c i k (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2380 D i k) ec81416_4995_1_1592 ec81416_4995_1_1609 (ec81416_4995_1_3073 D c i k ec81416_4995_1_1039 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_3006 D c i k) (ec81416_4995_1_3211 D c i k)) (ec81416_4995_1_3077 D c i k ec81416_4995_1_1086 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_3018 D c i k) (ec81416_4995_1_3174 D c i k)) (ec81416_4995_1_2377 D i k)))

private theorem ec81416_4995_1_3555 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2004 ec81416_4995_1_1839) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2004 ec81416_4995_1_1839 Bool.false Bool.false (ec81416_4995_1_3097 D c i k ec81416_4995_1_1999 Bool.false (nat_lit 17179869183) (ec81416_4995_1_3102 D c i k (ec81416_4995_1_2302 i) (ec81416_4995_1_2307 i) ec81416_4995_1_1686 ec81416_4995_1_1672 (ec81416_4995_1_3095 D c i k ec81416_4995_1_1178 (ec81416_4995_1_2302 i) (ec81416_4995_1_3087 D c i k) (ec81416_4995_1_3093 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_1152 (ec81416_4995_1_2307 i) (ec81416_4995_1_3070 D c i k) (ec81416_4995_1_3181 D c i k)) (ec81416_4995_1_2410 i))) (ec81416_4995_1_3477 D c i k)

private theorem ec81416_4995_1_3558 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2511 i) (Nat.add ec81416_4995_1_877 ec81416_4995_1_913) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3545 D c i genericMarker (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2511 i) ec81416_4995_1_856 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2511 i) (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) ec81416_4995_1_547 ec81416_4995_1_484 (ec81416_4995_1_2513 i ec81416_4995_1_106 (ec81416_4995_1_2265 i) (ec81416_4995_1_2330 i) (ec81416_4995_1_2517 i)) (ec81416_4995_1_2514 i ec81416_4995_1_65 (ec81416_4995_1_2272 i) ec81416_4995_1_448 (ec81416_4995_1_2765 i)) (ec81416_4995_1_2789 D c i genericMarker)))

private theorem ec81416_4995_1_3562 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2180 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2117 ec81416_4995_1_2180) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2117 ec81416_4995_1_2180 Bool.false Bool.true (ec81416_4995_1_3555 D c i k)

private theorem ec81416_4995_1_3567 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_2036 ec81416_4995_1_1823) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_2036 ec81416_4995_1_1823 Bool.false Bool.false (ec81416_4995_1_3058 D c i k ec81416_4995_1_2027 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_3056 D c i k) (ec81416_4995_1_2266 c k) (ec81416_4995_1_2255 c k) ec81416_4995_1_1893 ec81416_4995_1_1465 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_3056 D c i k) (ec81416_4995_1_50 c) (ec81416_4995_1_2235 k) ec81416_4995_1_1484 ec81416_4995_1_1492 (ec81416_4995_1_3057 D c i k ec81416_4995_1_863 (ec81416_4995_1_50 c) (ec81416_4995_1_2947 D c i k) (ec81416_4995_1_3275 D c i k)) (ec81416_4995_1_3057 D c i k ec81416_4995_1_881 (ec81416_4995_1_2235 k) (ec81416_4995_1_2953 D c i k) (ec81416_4995_1_3264 D c i k))) (ec81416_4995_1_3055 D c i k ec81416_4995_1_807 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2918 D c i k) (ec81416_4995_1_3287 D c i k)) (ec81416_4995_1_2510 c hc k a))) (ec81416_4995_1_3058 D c i k ec81416_4995_1_1812 Bool.false (nat_lit 125829094) (ec81416_4995_1_3059 D c i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) ec81416_4995_1_1388 ec81416_4995_1_1370 (ec81416_4995_1_3057 D c i k ec81416_4995_1_689 (ec81416_4995_1_2265 i) (ec81416_4995_1_2767 D c i k) (ec81416_4995_1_3314 D c i k)) (ec81416_4995_1_3324 D c i k) (ec81416_4995_1_2789 D c i genericMarker)))

private theorem ec81416_4995_1_3569 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) (Nat.add ec81416_4995_1_1494 ec81416_4995_1_1297) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2785 c i k ec81416_4995_1_1494 ec81416_4995_1_1297 Bool.true Bool.true (ec81416_4995_1_2781 c i k (ec81416_4995_1_2349 i) (ec81416_4995_1_2319 i) ec81416_4995_1_839 ec81416_4995_1_1162 (ec81416_4995_1_2783 c i k (ec81416_4995_1_2307 i) ec81416_4995_1_817 (nat_lit 65536) (ec81416_4995_1_2772 c i k ec81416_4995_1_185 (ec81416_4995_1_2307 i) (ec81416_4995_1_2539 c i k) (ec81416_4995_1_3160 c i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2771 c i k) (ec81416_4995_1_2278 i) ec81416_4995_1_292 ec81416_4995_1_730 ec81416_4995_1_735 (ec81416_4995_1_2773 c i k ec81416_4995_1_18 (ec81416_4995_1_2278 i) ec81416_4995_1_517 (ec81416_4995_1_3175 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2771 c i k) ec81416_4995_1_153 ec81416_4995_1_714 (nat_lit 1048576) (ec81416_4995_1_3196 c i k))) (ec81416_4995_1_2563 i)) (ec81416_4995_1_3485 D c i genericMarker k)

private theorem ec81416_4995_1_3570 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2275 c k) (ec81416_4995_1_2249 c k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1628 ec81416_4995_1_1834) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2275 c k) (ec81416_4995_1_2249 c k) ec81416_4995_1_1628 ec81416_4995_1_1834 (ec81416_4995_1_3098 D c i k (ec81416_4995_1_2255 c k) ec81416_4995_1_1614 (nat_lit 65536) (ec81416_4995_1_3095 D c i k ec81416_4995_1_984 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3015 D c i k) (ec81416_4995_1_3290 D c i k))) (ec81416_4995_1_3460 D c i k)

private theorem ec81416_4995_1_3571 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_253 (ec81416_4995_1_2285 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) (Nat.add ec81416_4995_1_877 ec81416_4995_1_913) ec81416_4995_1_253 (ec81416_4995_1_2285 i) (Nat.mul (nat_lit 2748756262912) ec81416_4995_1_340) (Nat.mul (nat_lit 5) ec81416_4995_1_430) (ec81416_4995_1_2541 i ec81416_4995_1_153 ec81416_4995_1_340 (nat_lit 2748756262912) (ec81416_4995_1_2514 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051688)) (ec81416_4995_1_2872 i))) (ec81416_4995_1_2525 i (ec81416_4995_1_2272 i) ec81416_4995_1_430 (nat_lit 5) (ec81416_4995_1_2513 i ec81416_4995_1_65 (ec81416_4995_1_2272 i) ec81416_4995_1_448 (ec81416_4995_1_2765 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3558 D c i genericMarker)

private theorem ec81416_4995_1_3572 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1628 ec81416_4995_1_1834) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3570 D c i k (ec81416_4995_1_2520 c hc k a)

private theorem ec81416_4995_1_3574 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) ec81416_4995_1_2066 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_2122 ec81416_4995_1_2066) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_2122 ec81416_4995_1_2066 Bool.false Bool.true (ec81416_4995_1_3567 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3578 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2035) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_2035 Bool.true (nat_lit 15) (ec81416_4995_1_3572 D c hc i k a)

private theorem ec81416_4995_1_3579 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.add ec81416_4995_1_485 ec81416_4995_1_626) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2506 i ec81416_4995_1_253 (ec81416_4995_1_2285 i) ec81416_4995_1_485 ec81416_4995_1_626 (ec81416_4995_1_2509 i ec81416_4995_1_153 ec81416_4995_1_331 (nat_lit 2748756262912) (ec81416_4995_1_2501 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961786114068)) (ec81416_4995_1_2827 i))) (ec81416_4995_1_2507 i (ec81416_4995_1_2272 i) ec81416_4995_1_555 (nat_lit 5) (ec81416_4995_1_2499 i ec81416_4995_1_100 (ec81416_4995_1_2272 i) (ec81416_4995_1_2290 i) (ec81416_4995_1_2492 i))) (ec81416_4995_1_3571 D c i genericMarker)

private theorem ec81416_4995_1_3580 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.mul (Nat.succ (nat_lit 65535)) ec81416_4995_1_903) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2508 i ec81416_4995_1_903 Bool.true (nat_lit 65535) (ec81416_4995_1_3579 D c i genericMarker)

private theorem ec81416_4995_1_3581 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) ec81416_4995_1_1195 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.add ec81416_4995_1_961 ec81416_4995_1_1195) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2500 i) ec81416_4995_1_961 ec81416_4995_1_1195 Bool.true Bool.true (ec81416_4995_1_3580 D c i genericMarker)

private theorem ec81416_4995_1_3582 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2313 c i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1923 ec81416_4995_1_1288) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_1923 ec81416_4995_1_1288 (ec81416_4995_1_3105 D c i k (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_1515 ec81416_4995_1_1547 (ec81416_4995_1_3095 D c i k ec81416_4995_1_794 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2957 D c i k) (ec81416_4995_1_3330 D c i k)) (ec81416_4995_1_3095 D c i k ec81416_4995_1_864 (ec81416_4995_1_2253 i) (ec81416_4995_1_2966 D c i k) (ec81416_4995_1_3322 D c i k))) (ec81416_4995_1_3094 D c i k ec81416_4995_1_55 (ec81416_4995_1_2316 c i k) ec81416_4995_1_497 (ec81416_4995_1_3387 D c i k))

private theorem ec81416_4995_1_3583 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1923 ec81416_4995_1_1288) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3582 D c i k (ec81416_4995_1_2318 c i k)

private theorem ec81416_4995_1_3584 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2062 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2039 ec81416_4995_1_2062) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2039 ec81416_4995_1_2062 Bool.true Bool.true (ec81416_4995_1_3578 D c hc i k a)

private theorem ec81416_4995_1_3588 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2023) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_2023 Bool.false (nat_lit 15) (ec81416_4995_1_3583 D c i k)

private theorem ec81416_4995_1_3589 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.add ec81416_4995_1_961 ec81416_4995_1_1195) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3581 D c i genericMarker (ec81416_4995_1_2508 i ec81416_4995_1_1145 Bool.true (nat_lit 4) (ec81416_4995_1_2506 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4995_1_2272 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2245 i) ec81416_4995_1_292) ec81416_4995_1_667 ec81416_4995_1_818 (ec81416_4995_1_2509 i (ec81416_4995_1_2272 i) ec81416_4995_1_568 (nat_lit 65536) (ec81416_4995_1_2501 i ec81416_4995_1_100 (ec81416_4995_1_2272 i) (ec81416_4995_1_2290 i) (ec81416_4995_1_2492 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2500 i) (ec81416_4995_1_2245 i) ec81416_4995_1_292 ec81416_4995_1_416 ec81416_4995_1_475 (ec81416_4995_1_2499 i ec81416_4995_1_67 (ec81416_4995_1_2245 i) ec81416_4995_1_518 (ec81416_4995_1_2752 i)) (ec81416_4995_1_2523 i (nat_lit 1048576) (ec81416_4995_1_2919 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2245 i)).2.1 (ec81416_4995_1_2744 D c i genericMarker))))

private theorem ec81416_4995_1_3590 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1805 ec81416_4995_1_1255) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_1805 ec81416_4995_1_1255 Bool.true Bool.true (ec81416_4995_1_3080 D c i k ec81416_4995_1_1795 Bool.true (nat_lit 4) (ec81416_4995_1_3079 D c i k (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) ec81416_4995_1_1317 ec81416_4995_1_1398 (ec81416_4995_1_3073 D c i k ec81416_4995_1_314 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2577 i k) (ec81416_4995_1_3350 D c i k)) (ec81416_4995_1_3338 D c i k) (ec81416_4995_1_2727 D c i genericMarker))) (ec81416_4995_1_3080 D c i k ec81416_4995_1_1206 Bool.true (nat_lit 4913074161978971491807555583) (ec81416_4995_1_3079 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_1170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_3074 D c i k)) (ec81416_4995_1_3373 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_4995_1_3591 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1838 ec81416_4995_1_1787) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_1838 ec81416_4995_1_1787 Bool.false Bool.false (ec81416_4995_1_3058 D c i k ec81416_4995_1_1828 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_3056 D c i k) (ec81416_4995_1_166 c) (ec81416_4995_1_2230 D c) ec81416_4995_1_1501 ec81416_4995_1_1290 (ec81416_4995_1_3061 D c i k (ec81416_4995_1_94 c) ec81416_4995_1_1477 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_3056 D c i k) (ec81416_4995_1_50 c) ec81416_4995_1_1477 (ec81416_4995_1_3055 D c i k ec81416_4995_1_863 (ec81416_4995_1_50 c) (ec81416_4995_1_2947 D c i k) (ec81416_4995_1_3275 D c i k)))) (ec81416_4995_1_3055 D c i k ec81416_4995_1_386 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2586 i k) (ec81416_4995_1_3337 D c i k)) (ec81416_4995_1_2221 D c))) (ec81416_4995_1_3058 D c i k ec81416_4995_1_1777 Bool.false (nat_lit 251658189) (ec81416_4995_1_3059 D c i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) ec81416_4995_1_1328 ec81416_4995_1_1357 (ec81416_4995_1_3057 D c i k ec81416_4995_1_494 (ec81416_4995_1_2297 i) (ec81416_4995_1_2658 D c i k) (ec81416_4995_1_3332 D c i k)) (ec81416_4995_1_3055 D c i k ec81416_4995_1_570 (ec81416_4995_1_2279 i) (ec81416_4995_1_2722 D c i k) (ec81416_4995_1_3325 D c i k)) (ec81416_4995_1_2393 i)))

private theorem ec81416_4995_1_3592 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2042 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2025 ec81416_4995_1_2042) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2025 ec81416_4995_1_2042 Bool.false Bool.false (ec81416_4995_1_3588 D c i k)

private theorem ec81416_4995_1_3593 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) ec81416_4995_1_2088 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1968 ec81416_4995_1_2088) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_1968 ec81416_4995_1_2088 Bool.true Bool.true (ec81416_4995_1_3590 D c i genericMarker k)

private theorem ec81416_4995_1_3597 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_282 (ec81416_4995_1_2270 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i) (Nat.add ec81416_4995_1_961 ec81416_4995_1_1195) ec81416_4995_1_282 (ec81416_4995_1_2270 i) (Nat.mul (nat_lit 180142490440957952) ec81416_4995_1_359) (Nat.mul (nat_lit 5) ec81416_4995_1_446) (ec81416_4995_1_2523 i (nat_lit 180142490440957952) (ec81416_4995_1_2919 i)) (ec81416_4995_1_2509 i (ec81416_4995_1_2245 i) ec81416_4995_1_446 (nat_lit 5) (ec81416_4995_1_2501 i ec81416_4995_1_67 (ec81416_4995_1_2245 i) ec81416_4995_1_518 (ec81416_4995_1_2752 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3589 D c i genericMarker)

private theorem ec81416_4995_1_3598 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) (Nat.add ec81416_4995_1_1360 ec81416_4995_1_1831) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2785 c i k ec81416_4995_1_1360 ec81416_4995_1_1831 Bool.false Bool.true (ec81416_4995_1_2780 c i k ec81416_4995_1_1313 Bool.false (nat_lit 65535) (ec81416_4995_1_2782 c i k (ec81416_4995_1_2302 i) (ec81416_4995_1_2307 i) ec81416_4995_1_868 ec81416_4995_1_795 (ec81416_4995_1_2772 c i k ec81416_4995_1_328 (ec81416_4995_1_2302 i) (ec81416_4995_1_2680 c i k) (ec81416_4995_1_3152 c i k)) (ec81416_4995_1_2773 c i k ec81416_4995_1_185 (ec81416_4995_1_2307 i) (ec81416_4995_1_2539 c i k) (ec81416_4995_1_3160 c i k)) (ec81416_4995_1_2410 i))) (ec81416_4995_1_3569 D c i genericMarker k)

private theorem ec81416_4995_1_3602 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add ec81416_4995_1_538 ec81416_4995_1_710) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2547 i k) ec81416_4995_1_282 (ec81416_4995_1_2270 i) ec81416_4995_1_538 ec81416_4995_1_710 (ec81416_4995_1_2559 i k ec81416_4995_1_153 ec81416_4995_1_455 (nat_lit 180142490440957952) (ec81416_4995_1_3013 i k)) (ec81416_4995_1_2571 i k (ec81416_4995_1_2245 i) ec81416_4995_1_643 (nat_lit 5) (ec81416_4995_1_2524 i k ec81416_4995_1_113 (ec81416_4995_1_2245 i) (ec81416_4995_1_2251 k) (ec81416_4995_1_2787 i k))) (ec81416_4995_1_3597 D c i genericMarker)

private theorem ec81416_4995_1_3605 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) ec81416_4995_1_1331 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add ec81416_4995_1_977 ec81416_4995_1_1331) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2556 i k ec81416_4995_1_977 ec81416_4995_1_1331 Bool.true Bool.false (ec81416_4995_1_3602 D c i genericMarker k)

private theorem ec81416_4995_1_3610 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add ec81416_4995_1_977 ec81416_4995_1_1331) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3605 D c i genericMarker k (ec81416_4995_1_2565 i k ec81416_4995_1_1275 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2547 i k) (ec81416_4995_1_2268 i k) (ec81416_4995_1_2259 i k) ec81416_4995_1_947 ec81416_4995_1_683 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2547 i k) k (ec81416_4995_1_2245 i) ec81416_4995_1_562 ec81416_4995_1_642 (ec81416_4995_1_2527 i k ec81416_4995_1_53 k ec81416_4995_1_410 (ec81416_4995_1_2905 i k)) (ec81416_4995_1_2527 i k ec81416_4995_1_113 (ec81416_4995_1_2245 i) (ec81416_4995_1_2251 k) (ec81416_4995_1_2787 i k))) (ec81416_4995_1_2524 i k ec81416_4995_1_181 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2358 i k) (ec81416_4995_1_2551 i k)) (ec81416_4995_1_2250 i k)))

private theorem ec81416_4995_1_3614 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1840 ec81416_4995_1_1869) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_1840 ec81416_4995_1_1869 Bool.false Bool.false (ec81416_4995_1_3080 D c i k ec81416_4995_1_1825 Bool.false (nat_lit 66584570) (ec81416_4995_1_3081 D c i k (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1394 ec81416_4995_1_1410 (ec81416_4995_1_3084 D c i k (ec81416_4995_1_2279 i) ec81416_4995_1_1374 (nat_lit 2) (ec81416_4995_1_3073 D c i k ec81416_4995_1_561 (ec81416_4995_1_2279 i) (ec81416_4995_1_2721 D c i k) (ec81416_4995_1_3339 D c i k))) (ec81416_4995_1_3077 D c i k ec81416_4995_1_698 (ec81416_4995_1_2265 i) (ec81416_4995_1_2766 D c i k) (ec81416_4995_1_3323 D c i k)) (ec81416_4995_1_2629 i))) (ec81416_4995_1_3080 D c i k ec81416_4995_1_1858 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_3074 D c i k) (ec81416_4995_1_166 c) (ec81416_4995_1_2230 D c) ec81416_4995_1_1543 ec81416_4995_1_1304 (ec81416_4995_1_3084 D c i k (ec81416_4995_1_94 c) ec81416_4995_1_1520 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_3074 D c i k) (ec81416_4995_1_50 c) ec81416_4995_1_1520 (ec81416_4995_1_3077 D c i k ec81416_4995_1_911 (ec81416_4995_1_50 c) (ec81416_4995_1_2958 D c i k) (ec81416_4995_1_3280 D c i k)))) (ec81416_4995_1_3077 D c i k ec81416_4995_1_314 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2577 i k) (ec81416_4995_1_3350 D c i k)) (ec81416_4995_1_2221 D c)))

private theorem ec81416_4995_1_3620 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1810 ec81416_4995_1_2051) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_1810 ec81416_4995_1_2051 Bool.false Bool.false (ec81416_4995_1_3080 D c i k ec81416_4995_1_1791 Bool.false (nat_lit 133169141) (ec81416_4995_1_3081 D c i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) ec81416_4995_1_1340 ec81416_4995_1_1366 (ec81416_4995_1_3073 D c i k ec81416_4995_1_435 (ec81416_4995_1_2297 i) (ec81416_4995_1_2647 D c i k) (ec81416_4995_1_3344 D c i k)) (ec81416_4995_1_3077 D c i k ec81416_4995_1_561 (ec81416_4995_1_2279 i) (ec81416_4995_1_2721 D c i k) (ec81416_4995_1_3339 D c i k)) (ec81416_4995_1_2393 i))) (ec81416_4995_1_3080 D c i k ec81416_4995_1_2047 Bool.false (nat_lit 5242879) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_3074 D c i k) (ec81416_4995_1_2266 c k) (ec81416_4995_1_2255 c k) ec81416_4995_1_1921 ec81416_4995_1_1502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_3074 D c i k) (ec81416_4995_1_50 c) (ec81416_4995_1_2235 k) ec81416_4995_1_1530 ec81416_4995_1_1553 (ec81416_4995_1_3073 D c i k ec81416_4995_1_911 (ec81416_4995_1_50 c) (ec81416_4995_1_2958 D c i k) (ec81416_4995_1_3280 D c i k)) (ec81416_4995_1_3073 D c i k ec81416_4995_1_939 (ec81416_4995_1_2235 k) (ec81416_4995_1_2964 D c i k) (ec81416_4995_1_3266 D c i k))) (ec81416_4995_1_3077 D c i k ec81416_4995_1_834 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2948 D c i k) (ec81416_4995_1_3291 D c i k)) (ec81416_4995_1_2510 c hc k a)))

private theorem ec81416_4995_1_3621 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add ec81416_4995_1_918 ec81416_4995_1_1668) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2556 i k ec81416_4995_1_918 ec81416_4995_1_1668 Bool.false Bool.true (ec81416_4995_1_2565 i k ec81416_4995_1_859 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2547 i k) ec81416_4995_1_153 k ec81416_4995_1_455 ec81416_4995_1_563 (ec81416_4995_1_3013 i k) (ec81416_4995_1_2524 i k ec81416_4995_1_53 k ec81416_4995_1_410 (ec81416_4995_1_2905 i k)) a)) (ec81416_4995_1_3610 D c i genericMarker k)

private theorem ec81416_4995_1_3622 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1186 ec81416_4995_1_1593) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3060 D c i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_1186 ec81416_4995_1_1593 (ec81416_4995_1_3061 D c i k ec81416_4995_1_153 ec81416_4995_1_1160 (nat_lit 18446744073709551616) (ec81416_4995_1_3057 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37138193799863778771085556760)) (ec81416_4995_1_3359 D c i k))) (ec81416_4995_1_3055 D c i k ec81416_4995_1_1085 (ec81416_4995_1_2302 i) (ec81416_4995_1_3040 D c i k) (ec81416_4995_1_3053 D c i k)) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3626 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) ec81416_4995_1_2133 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_2127 ec81416_4995_1_2133) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_2127 ec81416_4995_1_2133 Bool.false Bool.true (ec81416_4995_1_3620 D c hc i k a)

private theorem ec81416_4995_1_3628 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.mul (Nat.succ (nat_lit 503316379)) ec81416_4995_1_1833) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3058 D c i k ec81416_4995_1_1833 Bool.true (nat_lit 503316379) (ec81416_4995_1_3622 D c i genericMarker k)

private theorem ec81416_4995_1_3631 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT ec81416_4995_1_269 (ec81416_4995_1_2280 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) (Nat.add ec81416_4995_1_918 ec81416_4995_1_1668) ec81416_4995_1_269 (ec81416_4995_1_2280 i k) (Nat.mul (nat_lit 180142490440957957) ec81416_4995_1_510) (Nat.mul (nat_lit 5) ec81416_4995_1_677) (ec81416_4995_1_2571 i k ec81416_4995_1_153 ec81416_4995_1_510 (nat_lit 180142490440957957) (ec81416_4995_1_2524 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831888)) (ec81416_4995_1_2963 i k))) (ec81416_4995_1_2559 i k (ec81416_4995_1_2259 i k) ec81416_4995_1_677 (nat_lit 5) (ec81416_4995_1_2527 i k ec81416_4995_1_181 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2358 i k) (ec81416_4995_1_2551 i k))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3621 D c i genericMarker k a)

private theorem ec81416_4995_1_3632 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) ec81416_4995_1_2016 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1849 ec81416_4995_1_2016) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_1849 ec81416_4995_1_2016 Bool.true Bool.true (ec81416_4995_1_3628 D c i genericMarker k)

private theorem ec81416_4995_1_3633 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) (Nat.add ec81416_4995_1_316 ec81416_4995_1_479) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2384 i k ec81416_4995_1_269 (ec81416_4995_1_2280 i k) ec81416_4995_1_316 ec81416_4995_1_479 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2363 i k) ec81416_4995_1_153 ec81416_4995_1_231 (nat_lit 180142490440957957) (ec81416_4995_1_2371 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831848)) (ec81416_4995_1_2661 i k))) (ec81416_4995_1_2382 i k (ec81416_4995_1_2259 i k) ec81416_4995_1_333 (nat_lit 5) (ec81416_4995_1_2370 i k ec81416_4995_1_31 (ec81416_4995_1_2259 i k) ec81416_4995_1_521 (ec81416_4995_1_2362 i k))) (ec81416_4995_1_3631 D c i genericMarker k a)

private theorem ec81416_4995_1_3634 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) ec81416_4995_1_527 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) (Nat.add ec81416_4995_1_776 ec81416_4995_1_527) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2363 i k) ec81416_4995_1_776 ec81416_4995_1_527 Bool.true Bool.true (ec81416_4995_1_3633 D c i genericMarker k a)

private theorem ec81416_4995_1_3635 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) (Nat.add ec81416_4995_1_776 ec81416_4995_1_527) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3634 D c i genericMarker k a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2363 i k) ec81416_4995_1_327 Bool.true (nat_lit 90070497893548036) (ec81416_4995_1_2384 i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2363 i k)) (ec81416_4995_1_2739 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_4995_1_3636 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1205 ec81416_4995_1_1626) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3079 D c i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_1205 ec81416_4995_1_1626 (ec81416_4995_1_3084 D c i k ec81416_4995_1_153 ec81416_4995_1_1185 (nat_lit 18446744073709551616) (ec81416_4995_1_3073 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19652296647915885970666037048)) (ec81416_4995_1_3372 D c i k))) (ec81416_4995_1_3077 D c i k ec81416_4995_1_1124 (ec81416_4995_1_2302 i) (ec81416_4995_1_3046 D c i k) (ec81416_4995_1_3076 D c i k)) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3637 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18014398509481984) ec81416_4995_1_153) (ec81416_4995_1_2259 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) (Nat.add ec81416_4995_1_776 ec81416_4995_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18014398509481984) ec81416_4995_1_153) (ec81416_4995_1_2259 i k) (Nat.mul (nat_lit 18014398509481984) ec81416_4995_1_219) (ec81416_4995_1_175 ec81416_4995_1_31) (ec81416_4995_1_2382 i k ec81416_4995_1_153 ec81416_4995_1_219 (nat_lit 18014398509481984) (ec81416_4995_1_2739 i k)) (ec81416_4995_1_2371 i k ec81416_4995_1_31 (ec81416_4995_1_2259 i k) ec81416_4995_1_521 (ec81416_4995_1_2362 i k)) (nat_lit 4) ((by decide +kernel)) (ec81416_4995_1_3635 D c i genericMarker k a)

private theorem ec81416_4995_1_3638 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 54) ec81416_4995_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2259 i k)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_92 (nat_lit 54) (nat_lit 0) ec81416_4995_1_153 (ec81416_4995_1_2259 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec81416_4995_1_3637 D c i genericMarker k a)

private theorem ec81416_4995_1_3639 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.mul (Nat.succ (nat_lit 266338283)) ec81416_4995_1_1863) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3080 D c i k ec81416_4995_1_1863 Bool.true (nat_lit 266338283) (ec81416_4995_1_3636 D c i genericMarker k)

private theorem ec81416_4995_1_3640 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) ec81416_4995_1_2024 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1879 ec81416_4995_1_2024) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_1879 ec81416_4995_1_2024 Bool.true Bool.true (ec81416_4995_1_3639 D c i genericMarker k)

private theorem ec81416_4995_1_3641 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) (Nat.add ec81416_4995_1_906 ec81416_4995_1_361) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2548 i k) (ec81416_4995_1_319 ec81416_4995_1_800) (ec81416_4995_1_2276 i k) ec81416_4995_1_906 ec81416_4995_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2548 i k) ec81416_4995_1_273 ec81416_4995_1_800 ec81416_4995_1_464 ec81416_4995_1_620 (ec81416_4995_1_2543 i k ec81416_4995_1_27 ec81416_4995_1_273 (ec81416_4995_1_2360 i k) (ec81416_4995_1_2778 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2548 i k) ec81416_4995_1_763 ec81416_4995_1_577 (nat_lit 54) (ec81416_4995_1_2543 i k ec81416_4995_1_125 ec81416_4995_1_763 (ec81416_4995_1_2425 i k) (ec81416_4995_1_2549 i k)))) (ec81416_4995_1_2522 i k (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 224)) (ec81416_4995_1_2914 i k)) (ec81416_4995_1_3638 D c i genericMarker k a)

private theorem ec81416_4995_1_3644 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) (Nat.add ec81416_4995_1_716 ec81416_4995_1_1101) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2558 i k ec81416_4995_1_716 ec81416_4995_1_1101 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2548 i k) ec81416_4995_1_646 Bool.false (nat_lit 53) (ec81416_4995_1_2585 i k ec81416_4995_1_763 (nat_lit 0) ec81416_4995_1_573 (ec81416_4995_1_2568 i k) (ec81416_4995_1_2522 i k ec81416_4995_1_125 ec81416_4995_1_763 (ec81416_4995_1_2425 i k) (ec81416_4995_1_2549 i k)) ec81416_4995_1_2206)) (ec81416_4995_1_3641 D c i genericMarker k a)

private theorem ec81416_4995_1_3647 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) (Nat.add ec81416_4995_1_603 ec81416_4995_1_1406) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2558 i k ec81416_4995_1_603 ec81416_4995_1_1406 Bool.false Bool.true (ec81416_4995_1_2585 i k ec81416_4995_1_273 (nat_lit 0) ec81416_4995_1_482 (ec81416_4995_1_2568 i k) (ec81416_4995_1_2522 i k ec81416_4995_1_27 ec81416_4995_1_273 (ec81416_4995_1_2360 i k) (ec81416_4995_1_2778 i k)) ec81416_4995_1_524) (ec81416_4995_1_3644 D c i genericMarker k a)

private theorem ec81416_4995_1_3648 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2276 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) (Nat.add ec81416_4995_1_603 ec81416_4995_1_1406) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2276 i k) (nat_lit 0) (ec81416_4995_1_295 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2548 i k)) (ec81416_4995_1_2543 i k (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 224)) (ec81416_4995_1_2914 i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3647 D c i genericMarker k a)

private theorem ec81416_4995_1_3649 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add ec81416_4995_1_2017 ec81416_4995_1_2099) (Bool.or Bool.true Bool.false) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3421 i k (ec81416_4995_1_2944 i k ec81416_4995_1_1583 ec81416_4995_1_2026 Bool.false Bool.false (ec81416_4995_1_2942 i k ec81416_4995_1_1538 Bool.false (nat_lit 639) (ec81416_4995_1_2943 i k (ec81416_4995_1_2321 i k) (ec81416_4995_1_2320 i k) ec81416_4995_1_1153 ec81416_4995_1_929 (ec81416_4995_1_2937 i k ec81416_4995_1_575 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2726 i k) (ec81416_4995_1_3225 i k)) (ec81416_4995_1_2945 i k (ec81416_4995_1_2276 i k) ec81416_4995_1_888 (nat_lit 20) (ec81416_4995_1_2934 i k (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46468086191437308910507520)) (ec81416_4995_1_3281 i k))) (ec81416_4995_1_2376 i k))) (ec81416_4995_1_2944 i k ec81416_4995_1_1739 ec81416_4995_1_1755 Bool.false Bool.false (ec81416_4995_1_2942 i k ec81416_4995_1_1715 Bool.false (nat_lit 314879) (ec81416_4995_1_2943 i k (ec81416_4995_1_2324 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1346 ec81416_4995_1_1100 (ec81416_4995_1_2946 i k (ec81416_4995_1_2302 i) ec81416_4995_1_1306 (nat_lit 2) (ec81416_4995_1_2937 i k ec81416_4995_1_791 (ec81416_4995_1_2302 i) (ec81416_4995_1_2894 i k) (ec81416_4995_1_2935 i k))) (ec81416_4995_1_2934 i k ec81416_4995_1_471 (ec81416_4995_1_2281 i) (ec81416_4995_1_2674 i k) (ec81416_4995_1_3245 i k)) (ec81416_4995_1_2651 i))) (ec81416_4995_1_2942 i k ec81416_4995_1_1743 Bool.false (nat_lit 157439) (ec81416_4995_1_2943 i k (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1240 ec81416_4995_1_1273 (ec81416_4995_1_2946 i k (ec81416_4995_1_2279 i) ec81416_4995_1_1210 (nat_lit 2) (ec81416_4995_1_2937 i k ec81416_4995_1_695 (ec81416_4995_1_2279 i) (ec81416_4995_1_2792 i k) (ec81416_4995_1_3195 i k))) (ec81416_4995_1_2934 i k ec81416_4995_1_766 (ec81416_4995_1_2265 i) (ec81416_4995_1_2867 i k) (ec81416_4995_1_3155 i k)) (ec81416_4995_1_2629 i)))))

private theorem ec81416_4995_1_3650 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) (Nat.add (nat_lit 0) ec81416_4995_1_241) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2614 i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2276 i k) (nat_lit 0) ec81416_4995_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2614 i k)) (ec81416_4995_1_2609 i k (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec81416_4995_1_2813 i k)) (ec81416_4995_1_3648 D c i genericMarker k a)

private theorem ec81416_4995_1_3651 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) (Nat.mul (Nat.succ (nat_lit 19)) ec81416_4995_1_341) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2614 i k) ec81416_4995_1_341 Bool.true (nat_lit 19) (ec81416_4995_1_3650 D c i genericMarker k a)

private theorem ec81416_4995_1_3652 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) ec81416_4995_1_2173 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add ec81416_4995_1_2161 ec81416_4995_1_2173) (Bool.or Bool.true Bool.true) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2944 i k ec81416_4995_1_2161 ec81416_4995_1_2173 Bool.true Bool.true (ec81416_4995_1_3649 i k)

private theorem ec81416_4995_1_3653 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) ec81416_4995_1_738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) (Nat.add ec81416_4995_1_525 ec81416_4995_1_738) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2614 i k) ec81416_4995_1_525 ec81416_4995_1_738 Bool.true Bool.false (ec81416_4995_1_3651 D c i genericMarker k a)

private theorem ec81416_4995_1_3654 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2472 D i k) (ec81416_4995_1_2449 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1527 ec81416_4995_1_1767) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2472 D i k) (ec81416_4995_1_2449 D i k) ec81416_4995_1_1527 ec81416_4995_1_1767 (ec81416_4995_1_3098 D c i k (ec81416_4995_1_2451 D i k) ec81416_4995_1_1499 (nat_lit 65536) (ec81416_4995_1_3095 D c i k ec81416_4995_1_784 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2911 D c i k) (ec81416_4995_1_3341 D c i k))) (ec81416_4995_1_3541 D c i k)

private theorem ec81416_4995_1_3655 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) (Nat.add ec81416_4995_1_525 ec81416_4995_1_738) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3653 D c i genericMarker k a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2614 i k) (ec81416_4995_1_2320 i k) (ec81416_4995_1_2321 i k) ec81416_4995_1_367 ec81416_4995_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2614 i k) (ec81416_4995_1_2276 i k) ec81416_4995_1_234 (nat_lit 20) (ec81416_4995_1_2604 i k (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec81416_4995_1_2813 i k))) (ec81416_4995_1_2609 i k ec81416_4995_1_20 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2367 i k) (ec81416_4995_1_2610 i k)) (ec81416_4995_1_2376 i k))

private theorem ec81416_4995_1_3656 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1285 ec81416_4995_1_1690) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3103 D c i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_1285 ec81416_4995_1_1690 (ec81416_4995_1_3098 D c i k ec81416_4995_1_153 ec81416_4995_1_1234 (nat_lit 18446744073709551616) (ec81416_4995_1_3095 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650599933081496592238772516)) (ec81416_4995_1_3390 D c i k))) (ec81416_4995_1_3180 D c i k) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3657 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2771 c i k) (Nat.add ec81416_4995_1_1960 ec81416_4995_1_1994) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2785 c i k ec81416_4995_1_1960 ec81416_4995_1_1994 Bool.true Bool.true (ec81416_4995_1_2785 c i k ec81416_4995_1_788 ec81416_4995_1_1894 Bool.true Bool.false (ec81416_4995_1_2780 c i k ec81416_4995_1_745 Bool.true (nat_lit 1208925819614629173657599) (ec81416_4995_1_2781 c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_714 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2771 c i k)) (ec81416_4995_1_3196 c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec81416_4995_1_2785 c i k ec81416_4995_1_1641 ec81416_4995_1_1307 Bool.false Bool.false (ec81416_4995_1_2782 c i k (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_1428 ec81416_4995_1_771 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2771 c i k) (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_894 ec81416_4995_1_949 (ec81416_4995_1_2772 c i k ec81416_4995_1_481 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2730 c i k) (ec81416_4995_1_3069 c i k)) (ec81416_4995_1_2772 c i k ec81416_4995_1_567 (ec81416_4995_1_2253 i) (ec81416_4995_1_2746 c i k) (ec81416_4995_1_2774 c i k))) (ec81416_4995_1_2773 c i k ec81416_4995_1_95 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2343 i) (ec81416_4995_1_3168 c i k)) (ec81416_4995_1_2318 c i k)) (ec81416_4995_1_2782 c i k (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) ec81416_4995_1_727 ec81416_4995_1_954 (ec81416_4995_1_2772 c i k ec81416_4995_1_18 (ec81416_4995_1_2278 i) ec81416_4995_1_517 (ec81416_4995_1_3175 c i k)) (ec81416_4995_1_2773 c i k ec81416_4995_1_567 (ec81416_4995_1_2253 i) (ec81416_4995_1_2746 c i k) (ec81416_4995_1_2774 c i k)) (ec81416_4995_1_2263 i)))) (ec81416_4995_1_3598 D c i genericMarker k)

private theorem ec81416_4995_1_3658 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2321 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) (Nat.add ec81416_4995_1_525 ec81416_4995_1_738) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2321 i k) (nat_lit 0) (ec81416_4995_1_178 ec81416_4995_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2614 i k)) (ec81416_4995_1_2604 i k ec81416_4995_1_20 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2367 i k) (ec81416_4995_1_2610 i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3655 D c i genericMarker k a)

private theorem ec81416_4995_1_3659 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2321 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2252 k))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2321 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec81416_4995_1_2252 k)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2332 i k (ec81416_4995_1_2252 k) (ec81416_4995_1_3658 D c i genericMarker k a)

private theorem ec81416_4995_1_3662 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 17179869179)) ec81416_4995_1_1905) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_1905 Bool.true (nat_lit 17179869179) (ec81416_4995_1_3656 D c i genericMarker k)

private theorem ec81416_4995_1_3663 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_1957 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1918 ec81416_4995_1_1957) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1918 ec81416_4995_1_1957 Bool.true Bool.true (ec81416_4995_1_3662 D c i genericMarker k)

private theorem ec81416_4995_1_3668 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2223 c k) (ec81416_4995_1_2316 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516699349008) ec81416_4995_1_622 (ec81416_4995_1_2764 c i k) (Nat.add ec81416_4995_1_1960 ec81416_4995_1_1994) (ec81416_4995_1_2223 c k) (ec81416_4995_1_2316 c i k) (ec81416_4995_1_670 ec81416_4995_1_481) (ec81416_4995_1_673 ec81416_4995_1_95) (ec81416_4995_1_2773 c i k ec81416_4995_1_481 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2730 c i k) (ec81416_4995_1_3069 c i k)) (ec81416_4995_1_2772 c i k ec81416_4995_1_95 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2343 i) (ec81416_4995_1_3168 c i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3657 D c i genericMarker k)

private theorem ec81416_4995_1_3669 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2223 c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2316 c i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_155 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2355 c hc k a) (ec81416_4995_1_3668 D c i genericMarker k)

private theorem ec81416_4995_1_3672 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1851 ec81416_4995_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3464 D c i k (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_3092 D c i k) (ec81416_4995_1_166 c) (ec81416_4995_1_2230 D c) ec81416_4995_1_1646 ec81416_4995_1_1375 (ec81416_4995_1_3098 D c i k (ec81416_4995_1_94 c) ec81416_4995_1_1630 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_3092 D c i k) (ec81416_4995_1_50 c) ec81416_4995_1_1630 (ec81416_4995_1_3094 D c i k ec81416_4995_1_1042 (ec81416_4995_1_50 c) (ec81416_4995_1_3021 D c i k) (ec81416_4995_1_3274 D c i k)))) (ec81416_4995_1_3094 D c i k ec81416_4995_1_389 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2714 D c i k) (ec81416_4995_1_3377 D c i k)) (ec81416_4995_1_2221 D c))

private theorem ec81416_4995_1_3683 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1897 ec81416_4995_1_2083) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_1897 ec81416_4995_1_2083 Bool.false Bool.false (ec81416_4995_1_3080 D c i k ec81416_4995_1_1888 Bool.false (nat_lit 133169141) (ec81416_4995_1_3081 D c i k (ec81416_4995_1_2324 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1638 ec81416_4995_1_1271 (ec81416_4995_1_3084 D c i k (ec81416_4995_1_2302 i) ec81416_4995_1_1623 (nat_lit 2) (ec81416_4995_1_3073 D c i k ec81416_4995_1_1124 (ec81416_4995_1_2302 i) (ec81416_4995_1_3046 D c i k) (ec81416_4995_1_3076 D c i k))) (ec81416_4995_1_3077 D c i k ec81416_4995_1_228 (ec81416_4995_1_2281 i) (ec81416_4995_1_2411 i k) (ec81416_4995_1_3355 D c i k)) (ec81416_4995_1_2651 i))) (ec81416_4995_1_3614 D c i k)

private theorem ec81416_4995_1_3684 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1822 ec81416_4995_1_2067) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_1822 ec81416_4995_1_2067 Bool.false Bool.false (ec81416_4995_1_3058 D c i k ec81416_4995_1_1814 Bool.false (nat_lit 125829094) (ec81416_4995_1_3059 D c i k (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1376 ec81416_4995_1_1391 (ec81416_4995_1_3061 D c i k (ec81416_4995_1_2279 i) ec81416_4995_1_1349 (nat_lit 2) (ec81416_4995_1_3057 D c i k ec81416_4995_1_570 (ec81416_4995_1_2279 i) (ec81416_4995_1_2722 D c i k) (ec81416_4995_1_3325 D c i k))) (ec81416_4995_1_3055 D c i k ec81416_4995_1_689 (ec81416_4995_1_2265 i) (ec81416_4995_1_2767 D c i k) (ec81416_4995_1_3314 D c i k)) (ec81416_4995_1_2629 i))) (ec81416_4995_1_3591 D c i k)

private theorem ec81416_4995_1_3685 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2039 ec81416_4995_1_2062) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3584 D c hc i k a (ec81416_4995_1_3425 D c i k)

private theorem ec81416_4995_1_3686 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1467 ec81416_4995_1_1409) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3060 D c i k (ec81416_4995_1_2255 c k) (ec81416_4995_1_2351 c i k) ec81416_4995_1_1467 ec81416_4995_1_1409 (ec81416_4995_1_3057 D c i k ec81416_4995_1_807 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2918 D c i k) (ec81416_4995_1_3287 D c i k)) (ec81416_4995_1_3055 D c i k ec81416_4995_1_744 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2804 D c i k) (ec81416_4995_1_3308 D c i k)) (ec81416_4995_1_3669 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3687 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.mul (Nat.succ (nat_lit 26214399)) ec81416_4995_1_1856) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3058 D c i k ec81416_4995_1_1856 Bool.true (nat_lit 26214399) (ec81416_4995_1_3686 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3688 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) ec81416_4995_1_1969 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1868 ec81416_4995_1_1969) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_1868 ec81416_4995_1_1969 Bool.true Bool.true (ec81416_4995_1_3687 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3689 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1504 ec81416_4995_1_1442) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3079 D c i k (ec81416_4995_1_2255 c k) (ec81416_4995_1_2351 c i k) ec81416_4995_1_1504 ec81416_4995_1_1442 (ec81416_4995_1_3073 D c i k ec81416_4995_1_834 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2948 D c i k) (ec81416_4995_1_3291 D c i k)) (ec81416_4995_1_3077 D c i k ec81416_4995_1_728 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2803 D c i k) (ec81416_4995_1_3319 D c i k)) (ec81416_4995_1_3669 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3690 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.mul (Nat.succ (nat_lit 5242879)) ec81416_4995_1_1882) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3080 D c i k ec81416_4995_1_1882 Bool.true (nat_lit 5242879) (ec81416_4995_1_3689 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3691 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) ec81416_4995_1_1988 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1890 ec81416_4995_1_1988) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_1890 ec81416_4995_1_1988 Bool.true Bool.true (ec81416_4995_1_3690 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3692 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_1956 ec81416_4995_1_2078) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3547 D c i genericMarker k (ec81416_4995_1_3521 D c i k)

private theorem ec81416_4995_1_3693 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) ec81416_4995_1_2175 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_2142 ec81416_4995_1_2175) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_2142 ec81416_4995_1_2175 Bool.true Bool.false (ec81416_4995_1_3692 D c i genericMarker k)

private theorem ec81416_4995_1_3694 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1918 ec81416_4995_1_1957) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3663 D c i genericMarker k (ec81416_4995_1_3097 D c i k ec81416_4995_1_1953 Bool.true (nat_lit 17178820607) (ec81416_4995_1_3103 D c i k (ec81416_4995_1_2307 i) (ec81416_4995_1_2351 c i k) ec81416_4995_1_1679 ec81416_4995_1_1475 (ec81416_4995_1_3222 D c i k) (ec81416_4995_1_3094 D c i k ec81416_4995_1_746 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2868 D c i k) (ec81416_4995_1_3347 D c i k)) (ec81416_4995_1_3286 D c hc i genericMarker k a)))

private theorem ec81416_4995_1_3697 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1937 ec81416_4995_1_2095) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1937 ec81416_4995_1_2095 Bool.false Bool.false (ec81416_4995_1_3097 D c i k ec81416_4995_1_1925 Bool.false (nat_lit 1) (ec81416_4995_1_3102 D c i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_1309 ec81416_4995_1_1704 (ec81416_4995_1_3095 D c i k ec81416_4995_1_114 (ec81416_4995_1_2281 i) (ec81416_4995_1_2392 c i k) (ec81416_4995_1_3383 D c i k)) (ec81416_4995_1_3101 D c i k (ec81416_4995_1_2302 i) ec81416_4995_1_1690 (nat_lit 2) (ec81416_4995_1_3180 D c i k)) (ec81416_4995_1_2651 i))) (ec81416_4995_1_3672 D c i k)

private theorem ec81416_4995_1_3698 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2025 ec81416_4995_1_2042) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3592 D c i k (ec81416_4995_1_3533 D c i k)

private theorem ec81416_4995_1_3701 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_1968 ec81416_4995_1_2088) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3593 D c i genericMarker k (ec81416_4995_1_3554 D c i k)

private theorem ec81416_4995_1_3702 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) ec81416_4995_1_2178 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_2147 ec81416_4995_1_2178) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_2147 ec81416_4995_1_2178 Bool.true Bool.false (ec81416_4995_1_3701 D c i genericMarker k)

private theorem ec81416_4995_1_3710 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2079 ec81416_4995_1_2155) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2079 ec81416_4995_1_2155 Bool.false Bool.true (ec81416_4995_1_3097 D c i k ec81416_4995_1_2076 Bool.false (nat_lit 1048575) (ec81416_4995_1_3102 D c i k (ec81416_4995_1_2266 c k) (ec81416_4995_1_2255 c k) ec81416_4995_1_1974 ec81416_4995_1_1615 (ec81416_4995_1_3105 D c i k (ec81416_4995_1_50 c) (ec81416_4995_1_2235 k) ec81416_4995_1_1632 ec81416_4995_1_1642 (ec81416_4995_1_3095 D c i k ec81416_4995_1_1042 (ec81416_4995_1_50 c) (ec81416_4995_1_3021 D c i k) (ec81416_4995_1_3274 D c i k)) (ec81416_4995_1_3095 D c i k ec81416_4995_1_1075 (ec81416_4995_1_2235 k) (ec81416_4995_1_3041 D c i k) (ec81416_4995_1_3258 D c i k))) (ec81416_4995_1_3094 D c i k ec81416_4995_1_984 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3015 D c i k) (ec81416_4995_1_3290 D c i k)) (ec81416_4995_1_2510 c hc k a))) (ec81416_4995_1_3685 D c hc i k a)

private theorem ec81416_4995_1_3713 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_2082 ec81416_4995_1_2131) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3510 D c i k (ec81416_4995_1_3684 D c i k)

private theorem ec81416_4995_1_3714 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_2097 ec81416_4995_1_2136) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3534 D c i k (ec81416_4995_1_3683 D c i k)

private theorem ec81416_4995_1_3715 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2126 ec81416_4995_1_2145) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3463 D c i k (ec81416_4995_1_3697 D c i k)

private theorem ec81416_4995_1_3716 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1836 ec81416_4995_1_2144) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3465 D c i genericMarker k (ec81416_4995_1_3698 D c i k)

private theorem ec81416_4995_1_3717 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2117 ec81416_4995_1_2180) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3562 D c i k (ec81416_4995_1_3710 D c hc i k a)

private theorem ec81416_4995_1_3718 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2192 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2197 ec81416_4995_1_2192) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2197 ec81416_4995_1_2192 Bool.true Bool.true (ec81416_4995_1_3717 D c hc i k a)

private theorem ec81416_4995_1_3725 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_2142 ec81416_4995_1_2175) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3693 D c i genericMarker k (ec81416_4995_1_3713 D c i k)

private theorem ec81416_4995_1_3726 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) ec81416_4995_1_2205 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add ec81416_4995_1_2198 ec81416_4995_1_2205) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3062 D c i k ec81416_4995_1_2198 ec81416_4995_1_2205 Bool.true Bool.true (ec81416_4995_1_3725 D c i genericMarker k)

private theorem ec81416_4995_1_3727 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_2147 ec81416_4995_1_2178) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3702 D c i genericMarker k (ec81416_4995_1_3714 D c i k)

private theorem ec81416_4995_1_3728 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) ec81416_4995_1_2208 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add ec81416_4995_1_2201 ec81416_4995_1_2208) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3083 D c i k ec81416_4995_1_2201 ec81416_4995_1_2208 Bool.true Bool.true (ec81416_4995_1_3727 D c i genericMarker k)

private theorem ec81416_4995_1_3732 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2944 i k

private theorem ec81416_4995_1_3735 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_766 (ec81416_4995_1_2867 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3170 i k

private theorem ec81416_4995_1_3738 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2946 i k

private theorem ec81416_4995_1_3739 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) (ec81416_4995_1_2321 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_846 ec81416_4995_1_575) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3244 i k

private theorem ec81416_4995_1_3741 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_695 (ec81416_4995_1_2792 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3210 i k

private theorem ec81416_4995_1_3749 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add k_1 l) Bool.true :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2941 i k

private theorem ec81416_4995_1_3751 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) Bool.true → @LE.le Real Real.instLE (ec81416_4995_1_2245 i) k :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3107 i k

private theorem ec81416_4995_1_3753 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_846 d) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2934 i k

private theorem ec81416_4995_1_3755 :
    ∀ (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2942 i k

private theorem ec81416_4995_1_3757 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) ec81416_4995_1_890 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) (Bool.or Bool.false Bool.true) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3153 i k

private theorem ec81416_4995_1_3763 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2943 i k

private theorem ec81416_4995_1_3767 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_846 d) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2937 i k

private theorem ec81416_4995_1_3768 :
    ∀ (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2267 i) (ec81416_4995_1_2259 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) (Nat.add ec81416_4995_1_587 ec81416_4995_1_610) Bool.true :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3072 i k

private theorem ec81416_4995_1_3845 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3083 D c i k

private theorem ec81416_4995_1_3847 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1157 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3077 D c i k

private theorem ec81416_4995_1_3852 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3081 D c i k

private theorem ec81416_4995_1_3855 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3060 D c i k

private theorem ec81416_4995_1_3856 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec81416_4995_1_763) (Nat.mul (nat_lit 8) ec81416_4995_1_1032) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3216 D c i k

private theorem ec81416_4995_1_3857 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2884 D c i k

private theorem ec81416_4995_1_3866 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2885 D c i k

private theorem ec81416_4995_1_3872 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k

private theorem ec81416_4995_1_3873 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k

private theorem ec81416_4995_1_3874 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (ec81416_4995_1_2414 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_785 ec81416_4995_1_222) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3234 D c i k

private theorem ec81416_4995_1_3875 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3079 D c i k

private theorem ec81416_4995_1_3877 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1157 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3073 D c i k

private theorem ec81416_4995_1_3878 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3080 D c i k

private theorem ec81416_4995_1_3890 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2756 D c i genericMarker

private theorem ec81416_4995_1_3898 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_785 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3260 D c i k

private theorem ec81416_4995_1_3902 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_785 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2879 D c i k

private theorem ec81416_4995_1_3913 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1105 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3055 D c i k

private theorem ec81416_4995_1_3914 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_785 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2877 D c i k

private theorem ec81416_4995_1_3915 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_742 (ec81416_4995_1_2824 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3150 D c i k

private theorem ec81416_4995_1_3917 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1105 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3057 D c i k

private theorem ec81416_4995_1_3920 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2875 D c i k

private theorem ec81416_4995_1_3927 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2883 D c i k

private theorem ec81416_4995_1_3929 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2755 D c i genericMarker

private theorem ec81416_4995_1_3931 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1208 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3095 D c i k

private theorem ec81416_4995_1_3932 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3062 D c i k

private theorem ec81416_4995_1_3933 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3084 D c i k

private theorem ec81416_4995_1_3934 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_810 (ec81416_4995_1_2917 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3312 D c i k

private theorem ec81416_4995_1_3936 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2882 D c i k

private theorem ec81416_4995_1_3937 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_807 (ec81416_4995_1_2918 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3297 D c i k

private theorem ec81416_4995_1_3939 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2881 D c i k

private theorem ec81416_4995_1_3940 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2789 D c i genericMarker

private theorem ec81416_4995_1_3943 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_153) ec81416_4995_1_823 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153)) (Nat.mul n ec81416_4995_1_823) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2891 D c i k

private theorem ec81416_4995_1_3945 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k

private theorem ec81416_4995_1_3948 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3058 D c i k

private theorem ec81416_4995_1_3951 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2316 c i k) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3219 c hc i k a

private theorem ec81416_4995_1_3952 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2245 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2245 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2742 D c i genericMarker k

private theorem ec81416_4995_1_3957 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (ec81416_4995_1_3771 c i k) (ec81416_4995_1_3792 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec81416_4995_1_3792 D i k) (ec81416_4995_1_3771 c i k) h

private theorem ec81416_4995_1_3958 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3771 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3792 D i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec81416_4995_1_3771 c i k) (ec81416_4995_1_3792 D i k) (ec81416_4995_1_3957 D c i k h) (ec81416_4995_1_3951 c hc i k a)

private theorem ec81416_4995_1_3959 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_3792 D i k) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_3771 c i k) (ec81416_4995_1_3792 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_3771 c i k) (ec81416_4995_1_3951 c hc i k a)) (ec81416_4995_1_3957 D c i k h)

private theorem ec81416_4995_1_3960 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3792 D i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_3792 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_3792 D i k)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_3792 D i k) (ec81416_4995_1_3959 D c hc i k a h))

private theorem ec81416_4995_1_3963 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_3792 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec81416_4995_1_3804 D i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ ec81416_4995_1_154 (ec81416_4995_1_3792 D i k) (ec81416_4995_1_3804 D i k) (ec81416_4995_1_3959 D c hc i k a h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (Nat.add ec81416_4995_1_2207 ec81416_4995_1_2211) (ec81416_4995_1_3792 D i k) (ec81416_4995_1_2374 D i k) ec81416_4995_1_1348 (Nat.mul (nat_lit 2) ec81416_4995_1_1564) (ec81416_4995_1_3384 D c i k) (ec81416_4995_1_3098 D c i k (ec81416_4995_1_3804 D i k) ec81416_4995_1_1564 (nat_lit 2) (ec81416_4995_1_3931 D c i k ec81416_4995_1_899 (ec81416_4995_1_3804 D i k) (ec81416_4995_1_2976 D c i k) (ec81416_4995_1_3313 D c i k))) (nat_lit 262143) ((by decide +kernel)) (ec81416_4995_1_3872 D c i k ec81416_4995_1_2207 ec81416_4995_1_2211 Bool.true Bool.true (ec81416_4995_1_3872 D c i k ec81416_4995_1_2182 ec81416_4995_1_2190 Bool.true Bool.false (ec81416_4995_1_3872 D c i k ec81416_4995_1_1961 ec81416_4995_1_2169 Bool.true Bool.true (ec81416_4995_1_3872 D c i k ec81416_4995_1_1782 ec81416_4995_1_1330 Bool.true Bool.true (ec81416_4995_1_3945 D c i k ec81416_4995_1_1766 Bool.true (nat_lit 15) (ec81416_4995_1_3535 D c i k (ec81416_4995_1_3957 D c i k h))) (ec81416_4995_1_3945 D c i k ec81416_4995_1_1272 Bool.true (nat_lit 316912649983270373804442910719) (ec81416_4995_1_3873 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_3092 D c i k)) (ec81416_4995_1_3395 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_4995_1_3716 D c i genericMarker k)) (ec81416_4995_1_3715 D c i k)) (ec81416_4995_1_3718 D c hc i k a (ec81416_4995_1_3872 D c i k ec81416_4995_1_2134 ec81416_4995_1_2162 Bool.true Bool.true (ec81416_4995_1_3427 D c i genericMarker k (ec81416_4995_1_3527 D c i k (ec81416_4995_1_3945 D c i k ec81416_4995_1_1891 Bool.true (nat_lit 17178820607) (ec81416_4995_1_3873 D c i k (ec81416_4995_1_3798 c i k) (ec81416_4995_1_3774 D i k) ec81416_4995_1_1483 ec81416_4995_1_1506 (ec81416_4995_1_3931 D c i k ec81416_4995_1_746 (ec81416_4995_1_3798 c i k) (ec81416_4995_1_2868 D c i k) (ec81416_4995_1_3347 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_784 (ec81416_4995_1_3774 D i k) (ec81416_4995_1_2911 D c i k) (ec81416_4995_1_3341 D c i k)) (ec81416_4995_1_3958 D c hc i k a h))))) (ec81416_4995_1_3872 D c i k ec81416_4995_1_2000 ec81416_4995_1_2116 Bool.true Bool.true (ec81416_4995_1_3945 D c i k ec81416_4995_1_1997 Bool.true (nat_lit 262127) (ec81416_4995_1_3654 D c i k (ec81416_4995_1_3960 D c hc i k a h))) (ec81416_4995_1_3694 D c hc i genericMarker k a))))))

private theorem ec81416_4995_1_3966 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3732 i k

private theorem ec81416_4995_1_3967 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3763 i k

private theorem ec81416_4995_1_3969 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3738 i k

private theorem ec81416_4995_1_3970 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2931 i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.add k_1 l) Bool.true :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3749 i k

private theorem ec81416_4995_1_3973 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_695 (ec81416_4995_1_2792 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3741 i k

private theorem ec81416_4995_1_3975 :
    ∀ (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2931 i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3755 i k

private theorem ec81416_4995_1_3976 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) ec81416_4995_1_766 (ec81416_4995_1_2867 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3735 i k

private theorem ec81416_4995_1_3978 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_846 d) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3753 i k

private theorem ec81416_4995_1_3983 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) (ec81416_4995_1_2321 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_846 ec81416_4995_1_575) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3739 i k

private theorem ec81416_4995_1_3988 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46468086191437308910507520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46468086191437308910507520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46468086191437308910507520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_846 d) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3767 i k

private theorem ec81416_4995_1_4024 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3857 D c i k

private theorem ec81416_4995_1_4027 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3936 D c i k

private theorem ec81416_4995_1_4029 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_742 (ec81416_4995_1_2824 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3915 D c i k

private theorem ec81416_4995_1_4031 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_785 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3902 D c i k

private theorem ec81416_4995_1_4032 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3940 D c i genericMarker

private theorem ec81416_4995_1_4035 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3056 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3855 D c i k

private theorem ec81416_4995_1_4036 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3933 D c i k

private theorem ec81416_4995_1_4037 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3927 D c i k

private theorem ec81416_4995_1_4039 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3929 D c i genericMarker

private theorem ec81416_4995_1_4040 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1157 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3877 D c i k

private theorem ec81416_4995_1_4041 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19652296647915885970666037048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19652296647915885970666037048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19652296647915885970666037048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1157 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3847 D c i k

private theorem ec81416_4995_1_4043 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3939 D c i k

private theorem ec81416_4995_1_4045 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3866 D c i k

private theorem ec81416_4995_1_4046 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3852 D c i k

private theorem ec81416_4995_1_4048 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec81416_4995_1_763) (Nat.mul (nat_lit 8) ec81416_4995_1_1032) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3856 D c i k

private theorem ec81416_4995_1_4050 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) ec81416_4995_1_810 (ec81416_4995_1_2917 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3934 D c i k

private theorem ec81416_4995_1_4054 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3932 D c i k

private theorem ec81416_4995_1_4055 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_785 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3898 D c i k

private theorem ec81416_4995_1_4056 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1105 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3917 D c i k

private theorem ec81416_4995_1_4058 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3056 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3948 D c i k

private theorem ec81416_4995_1_4060 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (ec81416_4995_1_2414 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_785 ec81416_4995_1_222) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3874 D c i k

private theorem ec81416_4995_1_4061 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_153) ec81416_4995_1_823 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2876 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153)) (Nat.mul n ec81416_4995_1_823) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3943 D c i k

private theorem ec81416_4995_1_4064 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3878 D c i k

private theorem ec81416_4995_1_4067 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3920 D c i k

private theorem ec81416_4995_1_4068 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) ec81416_4995_1_807 (ec81416_4995_1_2918 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3937 D c i k

private theorem ec81416_4995_1_4069 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329849196485456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329849196485456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329849196485456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_785 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3914 D c i k

private theorem ec81416_4995_1_4071 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37138193799863778771085556760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37138193799863778771085556760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37138193799863778771085556760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1105 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3913 D c i k

private theorem ec81416_4995_1_4075 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3890 D c i genericMarker

private theorem ec81416_4995_1_4076 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3845 D c i k

private theorem ec81416_4995_1_4078 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3074 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3074 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3875 D c i k

private theorem ec81416_4995_1_4079 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3771 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3792 D i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ ec81416_4995_1_3958 D c hc i k a h

private theorem ec81416_4995_1_4080 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_91 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2325 i k))) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ ec81416_4995_1_3962_q846 D c hc i genericMarker k a h

private theorem ec81416_4995_1_4081 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_3792 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec81416_4995_1_3804 D i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ ec81416_4995_1_3963 D c hc i genericMarker k a h

private theorem ec81416_4995_1_4085_q846_oai :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add ec81416_4995_1_2132 ec81416_4995_1_2174) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k)) ↦ ec81416_4995_1_4024 D c i k ec81416_4995_1_2132 ec81416_4995_1_2174 Bool.true Bool.true (ec81416_4995_1_4024 D c i k ec81416_4995_1_1931 ec81416_4995_1_2045 Bool.true Bool.true (ec81416_4995_1_4024 D c i k ec81416_4995_1_1819 ec81416_4995_1_919 Bool.false Bool.true (ec81416_4995_1_4045 D c i k ec81416_4995_1_1799 Bool.false (nat_lit 399) (ec81416_4995_1_4027 D c i k (ec81416_4995_1_2282 k) (ec81416_4995_1_4015 D i k ec81416_4995_1_815) ec81416_4995_1_1171 ec81416_4995_1_1500 (ec81416_4995_1_4069 D c i k ec81416_4995_1_742 (ec81416_4995_1_2282 k) (ec81416_4995_1_4042 D c i k) (ec81416_4995_1_4067 D c i k)) (ec81416_4995_1_4037 D c i k (ec81416_4995_1_4007 D i k) ec81416_4995_1_815 ec81416_4995_1_932 ec81416_4995_1_1083 (ec81416_4995_1_4060 D c i k) (ec81416_4995_1_4048 D c i k)) (ec81416_4995_1_173 (ec81416_4995_1_2252 k) (ec81416_4995_1_4018 D i k) (ec81416_4995_1_204 (ec81416_4995_1_2357 k) (Nat.add ec81416_4995_1_619 ec81416_4995_1_739) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2252 k) (nat_lit 0) ec81416_4995_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2391 k)) (ec81416_4995_1_2389 k (nat_lit 1) (ec81416_4995_1_2252 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2697 k)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2391 k) ec81416_4995_1_619 ec81416_4995_1_739 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2391 k) ec81416_4995_1_492 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2391 k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2235 k) (nat_lit 0) ec81416_4995_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2391 k)) (ec81416_4995_1_2387 k ec81416_4995_1_12 (ec81416_4995_1_2235 k) (ec81416_4995_1_2298 k) (ec81416_4995_1_2385 k)) (ec81416_4995_1_2293 i (ec81416_4995_1_2235 k) (ec81416_4995_1_4075 D c i genericMarker) (ec81416_4995_1_3952 D c i genericMarker k (ec81416_4995_1_3751 i k (ec81416_4995_1_3757 i k (ec81416_4995_1_3768 i k (ec81416_4995_1_4083_q846 D c hc i genericMarker k a h h_1)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2391 k) (ec81416_4995_1_2258 k) (ec81416_4995_1_2252 k) ec81416_4995_1_423 ec81416_4995_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2391 k) (ec81416_4995_1_2235 k) ec81416_4995_1_339 (nat_lit 2) (ec81416_4995_1_2389 k ec81416_4995_1_12 (ec81416_4995_1_2235 k) (ec81416_4995_1_2298 k) (ec81416_4995_1_2385 k))) (ec81416_4995_1_2387 k (nat_lit 1) (ec81416_4995_1_2252 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2697 k)) (ec81416_4995_1_2304 k)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 19652296647915885970666037048) ec81416_4995_1_1157 (ec81416_4995_1_3071 D c i k) (Nat.add ec81416_4995_1_2201 ec81416_4995_1_2208) (ec81416_4995_1_2252 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec81416_4995_1_4018 D i k)) (ec81416_4995_1_1163 ec81416_4995_1_810) (Nat.mul (nat_lit 256) ec81416_4995_1_1612) (ec81416_4995_1_4041 D c i k ec81416_4995_1_810 (ec81416_4995_1_2252 k) (ec81416_4995_1_2917 D c i k) (ec81416_4995_1_3302 D c i k)) (ec81416_4995_1_4036 D c i k (ec81416_4995_1_4018 D i k) ec81416_4995_1_1612 (nat_lit 256) (ec81416_4995_1_4040 D c i k ec81416_4995_1_1086 (ec81416_4995_1_4018 D i k) (ec81416_4995_1_3018 D c i k) (ec81416_4995_1_3174 D c i k))) (nat_lit 20479) ((by decide +kernel)) Bool.true (ec81416_4995_1_3728 D c i genericMarker k (ec81416_4995_1_4076 D c i k ec81416_4995_1_2183 ec81416_4995_1_2191 Bool.true Bool.true (ec81416_4995_1_3626 D c hc i k a (ec81416_4995_1_4076 D c i k ec81416_4995_1_1837 ec81416_4995_1_2071 Bool.false Bool.true (ec81416_4995_1_4064 D c i k ec81416_4995_1_1826 Bool.false (nat_lit 66584570) (ec81416_4995_1_4046 D c i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) ec81416_4995_1_1413 ec81416_4995_1_1398 (ec81416_4995_1_4040 D c i k ec81416_4995_1_698 (ec81416_4995_1_2265 i) (ec81416_4995_1_2766 D c i k) (ec81416_4995_1_3323 D c i k)) (ec81416_4995_1_3338 D c i k) (ec81416_4995_1_4032 D c i genericMarker))) (ec81416_4995_1_4076 D c i k ec81416_4995_1_1781 ec81416_4995_1_1878 Bool.false Bool.true (ec81416_4995_1_4064 D c i k ec81416_4995_1_1768 Bool.false (nat_lit 133169141) (ec81416_4995_1_4046 D c i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1267 ec81416_4995_1_1333 (ec81416_4995_1_4040 D c i k ec81416_4995_1_228 (ec81416_4995_1_2281 i) (ec81416_4995_1_2411 i k) (ec81416_4995_1_3355 D c i k)) (ec81416_4995_1_4041 D c i k ec81416_4995_1_435 (ec81416_4995_1_2297 i) (ec81416_4995_1_2647 D c i k) (ec81416_4995_1_3344 D c i k)) (ec81416_4995_1_2821 i))) (ec81416_4995_1_4064 D c i k ec81416_4995_1_1866 Bool.true (nat_lit 5242879) (ec81416_4995_1_4078 D c i k (ec81416_4995_1_3990 c i k) (ec81416_4995_1_3996 D i k) ec81416_4995_1_1445 ec81416_4995_1_1471 (ec81416_4995_1_4040 D c i k ec81416_4995_1_728 (ec81416_4995_1_3990 c i k) (ec81416_4995_1_2803 D c i k) (ec81416_4995_1_3319 D c i k)) (ec81416_4995_1_4041 D c i k ec81416_4995_1_774 (ec81416_4995_1_3996 D i k) (ec81416_4995_1_4034 D c i k) (ec81416_4995_1_4050 D c i k)) (ec81416_4995_1_4079 D c hc i k a h)))))) (ec81416_4995_1_4076 D c i k ec81416_4995_1_2125 ec81416_4995_1_2158 Bool.true Bool.true (ec81416_4995_1_3640 D c i genericMarker k (ec81416_4995_1_4064 D c i k ec81416_4995_1_2022 Bool.true (nat_lit 5242879) (ec81416_4995_1_4078 D c i k (ec81416_4995_1_3996 D i k) (ec81416_4995_1_4013 D i k) ec81416_4995_1_1470 ec81416_4995_1_1865 (ec81416_4995_1_4040 D c i k ec81416_4995_1_774 (ec81416_4995_1_3996 D i k) (ec81416_4995_1_4034 D c i k) (ec81416_4995_1_4050 D c i k)) (ec81416_4995_1_3082 D c i k (ec81416_4995_1_3997 D i k) ec81416_4995_1_827 ec81416_4995_1_1597 ec81416_4995_1_1263 (ec81416_4995_1_4041 D c i k ec81416_4995_1_1039 (ec81416_4995_1_3997 D i k) (ec81416_4995_1_3006 D c i k) (ec81416_4995_1_3211 D c i k)) (ec81416_4995_1_3371 D c i k)) (ec81416_4995_1_4081 D c hc i genericMarker k a h)))) (ec81416_4995_1_4076 D c i k ec81416_4995_1_1902 ec81416_4995_1_2118 Bool.true Bool.true (ec81416_4995_1_4064 D c i k ec81416_4995_1_1895 Bool.true (nat_lit 260095) (ec81416_4995_1_4078 D c i k (ec81416_4995_1_2300 i) (ec81416_4995_1_3980 i k) ec81416_4995_1_1429 ec81416_4995_1_1570 (ec81416_4995_1_4036 D c i k (ec81416_4995_1_2272 i) ec81416_4995_1_1393 (nat_lit 256) (ec81416_4995_1_4040 D c i k ec81416_4995_1_649 (ec81416_4995_1_2272 i) (ec81416_4995_1_2747 D c i k) (ec81416_4995_1_3331 D c i k))) (ec81416_4995_1_4041 D c i k ec81416_4995_1_983 (ec81416_4995_1_3980 i k) (ec81416_4995_1_2972 D c i k) (ec81416_4995_1_3247 D c i k)) (ec81416_4995_1_4082_q846 D c hc i genericMarker k a h h_1))) (ec81416_4995_1_3691 D c hc i genericMarker k a (ec81416_4995_1_4064 D c i k ec81416_4995_1_1983 Bool.true (nat_lit 5201919) (ec81416_4995_1_3516 D c i k (ec81416_4995_1_4084_q846 D c hc i genericMarker k a h h_1)))))))))))) (ec81416_4995_1_4045 D c i k ec81416_4995_1_853 Bool.true (nat_lit 54974324927363) (ec81416_4995_1_4043 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_4059 D c i k)) (ec81416_4995_1_3259 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_4995_1_4024 D c i k ec81416_4995_1_1488 ec81416_4995_1_1924 Bool.true Bool.true (ec81416_4995_1_4045 D c i k ec81416_4995_1_1457 Bool.true (nat_lit 786355) (ec81416_4995_1_4043 D c i k ec81416_4995_1_254 ec81416_4995_1_805 ec81416_4995_1_848 ec81416_4995_1_1067 (ec81416_4995_1_4061 D c i k (nat_lit 69) (ec81416_4995_1_4055 D c i k)) (ec81416_4995_1_2892 D c i k (nat_lit 100) (ec81416_4995_1_3207 D c i k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec81416_4995_1_4024 D c i k ec81416_4995_1_1647 ec81416_4995_1_1407 Bool.true Bool.false (ec81416_4995_1_4045 D c i k ec81416_4995_1_1627 Bool.true (nat_lit 26213999) (ec81416_4995_1_4043 D c i k (ec81416_4995_1_3964 D c) (ec81416_4995_1_2299 i) ec81416_4995_1_1129 ec81416_4995_1_1149 (ec81416_4995_1_4069 D c i k ec81416_4995_1_639 (ec81416_4995_1_3964 D c) (ec81416_4995_1_2768 D i k) (ec81416_4995_1_3165 D c i k)) (ec81416_4995_1_4031 D c i k ec81416_4995_1_709 (ec81416_4995_1_2299 i) (ec81416_4995_1_4074 D c i k) (ec81416_4995_1_4029 D c i k)) (ec81416_4995_1_4039 D c i genericMarker))) (ec81416_4995_1_4045 D c i k ec81416_4995_1_1364 Bool.false (nat_lit 27487345049599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_4059 D c i k) ec81416_4995_1_270 ec81416_4995_1_741 ec81416_4995_1_862 ec81416_4995_1_902 (ec81416_4995_1_4061 D c i k (nat_lit 2) (ec81416_4995_1_4055 D c i k)) (ec81416_4995_1_4031 D c i k ec81416_4995_1_108 ec81416_4995_1_741 (ec81416_4995_1_2418 i k) (ec81416_4995_1_3235 D c i k)) ec81416_4995_1_969))))) (ec81416_4995_1_3537 D c i genericMarker k a (ec81416_4995_1_4024 D c i k ec81416_4995_1_1774 ec81416_4995_1_2061 Bool.false Bool.true (ec81416_4995_1_4045 D c i k ec81416_4995_1_1759 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_4059 D c i k) (ec81416_4995_1_4007 D i k) (ec81416_4995_1_3994 D i k) ec81416_4995_1_937 ec81416_4995_1_1512 (ec81416_4995_1_4069 D c i k ec81416_4995_1_222 (ec81416_4995_1_4007 D i k) (ec81416_4995_1_2473 i k) (ec81416_4995_1_3220 D c i k)) (ec81416_4995_1_4037 D c i k (ec81416_4995_1_174 D) (ec81416_4995_1_3965 i k) ec81416_4995_1_1007 ec81416_4995_1_1068 (ec81416_4995_1_4031 D c i k ec81416_4995_1_380 (ec81416_4995_1_174 D) (ec81416_4995_1_2690 D i k) (ec81416_4995_1_3205 D c i k)) (ec81416_4995_1_4031 D c i k ec81416_4995_1_597 (ec81416_4995_1_3965 i k) (ec81416_4995_1_2732 D i k) (ec81416_4995_1_3177 D c i k))) (ec81416_4995_1_4080 D c hc i genericMarker k a h))) (ec81416_4995_1_4024 D c i k ec81416_4995_1_1809 ec81416_4995_1_1798 Bool.true Bool.false (ec81416_4995_1_4045 D c i k ec81416_4995_1_1792 Bool.true (nat_lit 26213999) (ec81416_4995_1_4043 D c i k (ec81416_4995_1_2323 i ec81416_4995_1_826) (ec81416_4995_1_4007 D i k) ec81416_4995_1_1607 ec81416_4995_1_932 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_4059 D c i k) (ec81416_4995_1_2299 i) ec81416_4995_1_826 ec81416_4995_1_1141 ec81416_4995_1_1093 (ec81416_4995_1_4069 D c i k ec81416_4995_1_709 (ec81416_4995_1_2299 i) (ec81416_4995_1_4074 D c i k) (ec81416_4995_1_4029 D c i k)) (ec81416_4995_1_2887 D c i k ec81416_4995_1_763 ec81416_4995_1_1028 (nat_lit 3) (ec81416_4995_1_4069 D c i k ec81416_4995_1_473 ec81416_4995_1_763 (ec81416_4995_1_2723 D i k) (ec81416_4995_1_3198 D c i k)))) (ec81416_4995_1_4060 D c i k) (ec81416_4995_1_92 (nat_lit 3) (nat_lit 0) (ec81416_4995_1_2272 i) (ec81416_4995_1_4018 D i k) (ec81416_4995_1_4075 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 37138193799863778771085556760) ec81416_4995_1_1105 (ec81416_4995_1_3050 D c i k) (Nat.add ec81416_4995_1_2198 ec81416_4995_1_2205) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec81416_4995_1_2272 i)) (ec81416_4995_1_4018 D i k) (Nat.mul (nat_lit 8) ec81416_4995_1_1370) (ec81416_4995_1_1135 ec81416_4995_1_1014) (ec81416_4995_1_3064 D c i k (ec81416_4995_1_2272 i) ec81416_4995_1_1370 (nat_lit 8) (ec81416_4995_1_3324 D c i k)) (ec81416_4995_1_4056 D c i k ec81416_4995_1_1014 (ec81416_4995_1_4018 D i k) (ec81416_4995_1_3011 D c i k) (ec81416_4995_1_3173 D c i k)) (nat_lit 26214399) ((by decide +kernel)) (ec81416_4995_1_3726 D c i genericMarker k (ec81416_4995_1_4054 D c i k ec81416_4995_1_2172 ec81416_4995_1_2189 Bool.true Bool.true (ec81416_4995_1_3574 D c hc i genericMarker k a (ec81416_4995_1_4054 D c i k ec81416_4995_1_1764 ec81416_4995_1_1861 Bool.false Bool.true (ec81416_4995_1_4058 D c i k ec81416_4995_1_1747 Bool.false (nat_lit 251658189) (ec81416_4995_1_3059 D c i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1241 ec81416_4995_1_1315 (ec81416_4995_1_4056 D c i k ec81416_4995_1_189 (ec81416_4995_1_2281 i) (ec81416_4995_1_2398 i k) (ec81416_4995_1_3342 D c i k)) (ec81416_4995_1_4071 D c i k ec81416_4995_1_494 (ec81416_4995_1_2297 i) (ec81416_4995_1_2658 D c i k) (ec81416_4995_1_3332 D c i k)) (ec81416_4995_1_2821 i))) (ec81416_4995_1_4058 D c i k ec81416_4995_1_1844 Bool.true (nat_lit 26214399) (ec81416_4995_1_4035 D c i k (ec81416_4995_1_3990 c i k) (ec81416_4995_1_3996 D i k) ec81416_4995_1_1412 ec81416_4995_1_1440 (ec81416_4995_1_4056 D c i k ec81416_4995_1_744 (ec81416_4995_1_3990 c i k) (ec81416_4995_1_2804 D c i k) (ec81416_4995_1_3308 D c i k)) (ec81416_4995_1_4071 D c i k ec81416_4995_1_782 (ec81416_4995_1_3996 D i k) (ec81416_4995_1_4057 D c i k) (ec81416_4995_1_4068 D c i k)) (ec81416_4995_1_4079 D c hc i k a h))))) (ec81416_4995_1_4054 D c i k ec81416_4995_1_2119 ec81416_4995_1_2148 Bool.true Bool.true (ec81416_4995_1_3632 D c i genericMarker k (ec81416_4995_1_4058 D c i k ec81416_4995_1_2010 Bool.true (nat_lit 26214399) (ec81416_4995_1_4035 D c i k (ec81416_4995_1_3996 D i k) (ec81416_4995_1_4013 D i k) ec81416_4995_1_1452 ec81416_4995_1_1835 (ec81416_4995_1_4056 D c i k ec81416_4995_1_782 (ec81416_4995_1_3996 D i k) (ec81416_4995_1_4057 D c i k) (ec81416_4995_1_4068 D c i k)) (ec81416_4995_1_3063 D c i k (ec81416_4995_1_3997 D i k) ec81416_4995_1_827 ec81416_4995_1_1549 ec81416_4995_1_1233 (ec81416_4995_1_4071 D c i k ec81416_4995_1_1006 (ec81416_4995_1_3997 D i k) (ec81416_4995_1_2978 D c i k) (ec81416_4995_1_3204 D c i k)) (ec81416_4995_1_3358 D c i k)) (ec81416_4995_1_4081 D c hc i genericMarker k a h)))) (ec81416_4995_1_4054 D c i k ec81416_4995_1_1885 ec81416_4995_1_2110 Bool.true Bool.true (ec81416_4995_1_4058 D c i k ec81416_4995_1_1873 Bool.true (nat_lit 1310719) (ec81416_4995_1_4035 D c i k (ec81416_4995_1_2300 i) (ec81416_4995_1_3980 i k) ec81416_4995_1_1403 ec81416_4995_1_1524 (ec81416_4995_1_3061 D c i k (ec81416_4995_1_2272 i) ec81416_4995_1_1369 (nat_lit 256) (ec81416_4995_1_4056 D c i k ec81416_4995_1_637 (ec81416_4995_1_2272 i) (ec81416_4995_1_2748 D c i k) (ec81416_4995_1_3320 D c i k))) (ec81416_4995_1_4071 D c i k ec81416_4995_1_928 (ec81416_4995_1_3980 i k) (ec81416_4995_1_2962 D c i k) (ec81416_4995_1_3241 D c i k)) (ec81416_4995_1_4082_q846 D c hc i genericMarker k a h h_1))) (ec81416_4995_1_3688 D c hc i genericMarker k a (ec81416_4995_1_4058 D c i k ec81416_4995_1_1964 Bool.true (nat_lit 26214399) (ec81416_4995_1_3476 D c i k (ec81416_4995_1_4084_q846 D c hc i genericMarker k a h h_1)))))))))))) (ec81416_4995_1_4045 D c i k ec81416_4995_1_1785 Bool.false (nat_lit 399) (ec81416_4995_1_4027 D c i k (ec81416_4995_1_3984 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2282 k) ec81416_4995_1_815) ec81416_4995_1_847 ec81416_4995_1_1622 (ec81416_4995_1_4069 D c i k ec81416_4995_1_3 (ec81416_4995_1_3984 i k) ec81416_4995_1_411 (ec81416_4995_1_3246 D c i k)) (ec81416_4995_1_4037 D c i k (ec81416_4995_1_2282 k) ec81416_4995_1_815 ec81416_4995_1_1189 ec81416_4995_1_1083 (ec81416_4995_1_4031 D c i k ec81416_4995_1_742 (ec81416_4995_1_2282 k) (ec81416_4995_1_4042 D c i k) (ec81416_4995_1_4067 D c i k)) (ec81416_4995_1_4048 D c i k)) (ec81416_4995_1_3659 D c i genericMarker k a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 46468086191437308910507520) ec81416_4995_1_846 (ec81416_4995_1_2921 i k) (Nat.add ec81416_4995_1_2161 ec81416_4995_1_2173) (ec81416_4995_1_3980 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec81416_4995_1_2252 k)) ec81416_4995_1_1138 (Nat.mul (nat_lit 256) ec81416_4995_1_965) (ec81416_4995_1_3983 i k) (ec81416_4995_1_3969 i k (ec81416_4995_1_2252 k) ec81416_4995_1_965 (nat_lit 256) (ec81416_4995_1_3988 i k ec81416_4995_1_142 (ec81416_4995_1_2252 k) (ec81416_4995_1_2420 i k) (ec81416_4995_1_3269 i k))) (nat_lit 24) ((by decide +kernel)) Bool.true (ec81416_4995_1_3652 i k (ec81416_4995_1_3966 i k ec81416_4995_1_2103 ec81416_4995_1_2109 Bool.false Bool.true (ec81416_4995_1_3966 i k ec81416_4995_1_1711 ec81416_4995_1_2018 Bool.false Bool.false (ec81416_4995_1_3975 i k ec81416_4995_1_1684 Bool.false (nat_lit 314879) (ec81416_4995_1_3967 i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) ec81416_4995_1_1174 ec81416_4995_1_1207 (ec81416_4995_1_3988 i k ec81416_4995_1_645 (ec81416_4995_1_2297 i) (ec81416_4995_1_3974 i k) (ec81416_4995_1_3973 i k)) (ec81416_4995_1_3978 i k ec81416_4995_1_695 (ec81416_4995_1_2279 i) (ec81416_4995_1_2792 i k) (ec81416_4995_1_3195 i k)) (ec81416_4995_1_2393 i))) (ec81416_4995_1_3966 i k ec81416_4995_1_1752 ec81416_4995_1_1669 Bool.false Bool.false (ec81416_4995_1_3975 i k ec81416_4995_1_1742 Bool.false (nat_lit 157439) (ec81416_4995_1_3967 i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) ec81416_4995_1_1289 ec81416_4995_1_1251 (ec81416_4995_1_3988 i k ec81416_4995_1_766 (ec81416_4995_1_2265 i) (ec81416_4995_1_2867 i k) (ec81416_4995_1_3155 i k)) (ec81416_4995_1_3978 i k ec81416_4995_1_747 (ec81416_4995_1_2272 i) (ec81416_4995_1_3982 i k) (ec81416_4995_1_3976 i k)) (ec81416_4995_1_4032 D c i genericMarker))) (ec81416_4995_1_3975 i k ec81416_4995_1_1637 Bool.false (nat_lit 314879) (ec81416_4995_1_3967 i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1126 ec81416_4995_1_1190 (ec81416_4995_1_3988 i k ec81416_4995_1_471 (ec81416_4995_1_2281 i) (ec81416_4995_1_2674 i k) (ec81416_4995_1_3245 i k)) (ec81416_4995_1_3978 i k ec81416_4995_1_645 (ec81416_4995_1_2297 i) (ec81416_4995_1_3974 i k) (ec81416_4995_1_3973 i k)) (ec81416_4995_1_2821 i))))) (ec81416_4995_1_3539 D c i genericMarker k (ec81416_4995_1_3966 i k ec81416_4995_1_1727 ec81416_4995_1_1780 Bool.true Bool.true (ec81416_4995_1_3975 i k ec81416_4995_1_1707 Bool.true (nat_lit 614) (ec81416_4995_1_3970 i k (ec81416_4995_1_2300 i) (ec81416_4995_1_3980 i k) ec81416_4995_1_1293 ec81416_4995_1_1138 (ec81416_4995_1_3969 i k (ec81416_4995_1_2272 i) ec81416_4995_1_1244 (nat_lit 256) (ec81416_4995_1_3988 i k ec81416_4995_1_747 (ec81416_4995_1_2272 i) (ec81416_4995_1_3982 i k) (ec81416_4995_1_3976 i k))) (ec81416_4995_1_3983 i k) (ec81416_4995_1_4082_q846 D c hc i genericMarker k a h h_1))) (ec81416_4995_1_3975 i k ec81416_4995_1_1769 Bool.true (nat_lit 12799) (ec81416_4995_1_3970 i k (ec81416_4995_1_3981 i k) (ec81416_4995_1_2260 k) ec81416_4995_1_897 ec81416_4995_1_1572 (ec81416_4995_1_3988 i k (nat_lit 1) (ec81416_4995_1_3981 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46468086191437308910507520)) (ec81416_4995_1_3281 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2931 i k) (ec81416_4995_1_2235 k) ec81416_4995_1_827 ec81416_4995_1_1060 ec81416_4995_1_1090 (ec81416_4995_1_3978 i k ec81416_4995_1_313 (ec81416_4995_1_2235 k) (ec81416_4995_1_2623 i k) (ec81416_4995_1_3252 i k)) (ec81416_4995_1_2945 i k ec81416_4995_1_763 ec81416_4995_1_1021 (nat_lit 1) (ec81416_4995_1_3978 i k ec81416_4995_1_210 ec81416_4995_1_763 (ec81416_4995_1_2569 i k) (ec81416_4995_1_3265 i k)))) (ec81416_4995_1_4084_q846 D c hc i genericMarker k a h h_1))))))))))))))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4085_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4085_q846_oai
