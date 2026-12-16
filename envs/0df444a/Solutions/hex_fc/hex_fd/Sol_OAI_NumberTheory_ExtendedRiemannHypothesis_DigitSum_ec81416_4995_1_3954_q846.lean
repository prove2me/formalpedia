-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3954_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:57:24.116203+00:00
-- url     : https://prove2.me/submissions/52d988be-f299-4db2-9fa3-b6120023b002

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
import Theorems.hex_01.hex_20.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_mul_q846

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec81416_4995_1_302 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_232) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5497512525864) ec81416_4995_1_232

private theorem ec81416_4995_1_308 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_350 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_354 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_232) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5497512525864) ec81416_4995_1_232

private theorem ec81416_4995_1_362 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) ec81416_4995_1_232) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5497512525864) ec81416_4995_1_232 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497512525864) ec81416_4995_1_232 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5497512525864) ec81416_4995_1_232

private theorem ec81416_4995_1_366 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s ec81416_4995_1_208 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec81416_4995_1_208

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

private theorem ec81416_4995_1_2262 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2247 i).1

private theorem ec81416_4995_1_2283 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_4995_1_2237 i) ec81416_4995_1_1049

private theorem ec81416_4995_1_2284 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2283 i).2

private theorem ec81416_4995_1_2293 :
    ∀ (i : Nat) (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) → @LE.le Real Real.instLE (ec81416_4995_1_2272 i) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i)

private theorem ec81416_4995_1_2332 :
    ∀ (i : Nat) (k y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2321 i k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2321 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2321 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_173 (ec81416_4995_1_2321 i k)

private theorem ec81416_4995_1_2344 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (ec81416_4995_1_2265 i)) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_4995_1_1063 (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_4995_1_1076

private theorem ec81416_4995_1_2362 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k)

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

private theorem ec81416_4995_1_2382 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2363 i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2363 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2363 i k)

private theorem ec81416_4995_1_2384 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2363 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2363 i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) (Nat.add k_1 l) Bool.true :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2363 i k)

private theorem ec81416_4995_1_2393 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2284 i).2.1 (ec81416_4995_1_2248 i)

private theorem ec81416_4995_1_2407 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2242 i) (ec81416_4995_1_2273 i) (ec81416_4995_1_2243 i)

private theorem ec81416_4995_1_2456 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_221 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2459 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) ec81416_4995_1_105 (ec81416_4995_1_2448 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_200 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2464 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_205 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2467 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) ec81416_4995_1_232 (ec81416_4995_1_2458 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_384 (ec81416_4995_1_2458 i)

private theorem ec81416_4995_1_2469 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) d t :=
  fun (i : Nat) ↦ ec81416_4995_1_302 (ec81416_4995_1_2460 i)

private theorem ec81416_4995_1_2471 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497512525864) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497512525864) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497512525864) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2458 i) d t :=
  fun (i : Nat) ↦ ec81416_4995_1_302 (ec81416_4995_1_2458 i)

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

private theorem ec81416_4995_1_2527 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 720569961763831888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 720569961763831888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 720569961763831888) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_343 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)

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

private theorem ec81416_4995_1_2556 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2547 i k)

private theorem ec81416_4995_1_2558 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2548 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2548 i k)

private theorem ec81416_4995_1_2559 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2547 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2547 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2547 i k)

private theorem ec81416_4995_1_2565 :
    ∀ (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2547 i k)

private theorem ec81416_4995_1_2567 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2531 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2531 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2531 i)

private theorem ec81416_4995_1_2568 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2548 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2548 i k)

private theorem ec81416_4995_1_2571 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2547 i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2547 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2547 i k)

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

private theorem ec81416_4995_1_2589 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_64 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2232 D c (nat_lit 2) (ec81416_4995_1_64 i) (@id (ec81416_4995_1_1300 D c (ec81416_4995_1_64 i)) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec81416_4995_1_62 (ec81416_4995_1_1381 D c) (ec81416_4995_1_1441 D c) i genericMarker.1.2.1.1.1.1))

private theorem ec81416_4995_1_2598 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2578 i)

private theorem ec81416_4995_1_2599 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2578 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2578 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2578 i)

private theorem ec81416_4995_1_2604 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_120 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)

private theorem ec81416_4995_1_2609 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_120 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)

private theorem ec81416_4995_1_2610 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k)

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

private theorem ec81416_4995_1_2628 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748778545172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748778545172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)

private theorem ec81416_4995_1_2629 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_4995_1_2279 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_4995_1_2265 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_4995_1_2344 i)

private theorem ec81416_4995_1_2631 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_198 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2632 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748778545172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748778545172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748778545172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_209 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)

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

private theorem ec81416_4995_1_2646 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_325 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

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

private theorem ec81416_4995_1_2657 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_325 (ec81416_4995_1_2620 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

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

private theorem ec81416_4995_1_2716 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) ec81416_4995_1_153 ec81416_4995_1_572 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_572) :=
  fun (i : Nat) ↦ ec81416_4995_1_2707 i ec81416_4995_1_153 ec81416_4995_1_572

private theorem ec81416_4995_1_2727 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2224 D c (nat_lit 1) (ec81416_4995_1_2272 i) (ec81416_4995_1_2672 D c i genericMarker)

private theorem ec81416_4995_1_2728 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2227 D c (ec81416_4995_1_2245 i) (ec81416_4995_1_2231 D c) (ec81416_4995_1_2224 D c (nat_lit 2) (ec81416_4995_1_2245 i) (ec81416_4995_1_2589 D c i genericMarker))

private theorem ec81416_4995_1_2729 :
    ∀ (i : Nat), @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) (ec81416_4995_1_2242 i) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2254 i).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) ((ec81416_4995_1_2283 i).1 (ec81416_4995_1_2248 i)) (ec81416_4995_1_2407 i))

private theorem ec81416_4995_1_2739 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_104 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2370 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831848)) (ec81416_4995_1_2661 i k)

private theorem ec81416_4995_1_2744 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2728 D c i genericMarker)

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

private theorem ec81416_4995_1_2763 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i) ec81416_4995_1_12 (ec81416_4995_1_2336 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_216 (ec81416_4995_1_2480 i) ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i)

private theorem ec81416_4995_1_2765 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) ec81416_4995_1_106 (ec81416_4995_1_2330 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2519 i ec81416_4995_1_106 (ec81416_4995_1_2265 i) (ec81416_4995_1_2330 i) (ec81416_4995_1_2517 i)

private theorem ec81416_4995_1_2778 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) ec81416_4995_1_125 (ec81416_4995_1_2425 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2537 i k ec81416_4995_1_125 ec81416_4995_1_763 (ec81416_4995_1_2425 i k) (ec81416_4995_1_2549 i k)

private theorem ec81416_4995_1_2784 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) ec81416_4995_1_136 (ec81416_4995_1_2346 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2533 i ec81416_4995_1_136 (ec81416_4995_1_2265 i) (ec81416_4995_1_2346 i) (ec81416_4995_1_2552 i)

private theorem ec81416_4995_1_2787 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) ec81416_4995_1_181 (ec81416_4995_1_2358 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2535 i k ec81416_4995_1_181 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2358 i k) (ec81416_4995_1_2551 i k)

private theorem ec81416_4995_1_2789 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2237 i) (ec81416_4995_1_2245 i) ((ec81416_4995_1_2247 i).2.1 (ec81416_4995_1_2744 D c i genericMarker))

private theorem ec81416_4995_1_2802 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) ec81416_4995_1_122 (ec81416_4995_1_2348 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2580 i ec81416_4995_1_122 (ec81416_4995_1_2302 i) (ec81416_4995_1_2348 i) (ec81416_4995_1_2583 i)

private theorem ec81416_4995_1_2813 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) ec81416_4995_1_20 (ec81416_4995_1_2367 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) ec81416_4995_1_20 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2367 i k) (ec81416_4995_1_2610 i k)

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

private theorem ec81416_4995_1_2861 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525864) ec81416_4995_1_232 (ec81416_4995_1_2460 i) ec81416_4995_1_35 ec81416_4995_1_444 :=
  fun (i : Nat) ↦ ec81416_4995_1_2469 i ec81416_4995_1_35 (ec81416_4995_1_2297 i) ec81416_4995_1_444 (ec81416_4995_1_2757 i)

private theorem ec81416_4995_1_2870 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_237 (ec81416_4995_1_2452 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)

private theorem ec81416_4995_1_2872 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) ec81416_4995_1_65 ec81416_4995_1_448 :=
  fun (i : Nat) ↦ ec81416_4995_1_2519 i ec81416_4995_1_65 (ec81416_4995_1_2272 i) ec81416_4995_1_448 (ec81416_4995_1_2765 i)

private theorem ec81416_4995_1_2904 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) ec81416_4995_1_30 ec81416_4995_1_421 :=
  fun (i : Nat) ↦ ec81416_4995_1_2533 i ec81416_4995_1_30 (ec81416_4995_1_2279 i) ec81416_4995_1_421 (ec81416_4995_1_2784 i)

private theorem ec81416_4995_1_2905 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) ec81416_4995_1_113 (ec81416_4995_1_2251 k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2535 i k ec81416_4995_1_113 (ec81416_4995_1_2245 i) (ec81416_4995_1_2251 k) (ec81416_4995_1_2787 i k)

private theorem ec81416_4995_1_2914 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 224) ec81416_4995_1_199 (ec81416_4995_1_2496 i k) ec81416_4995_1_27 (ec81416_4995_1_2360 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2537 i k ec81416_4995_1_27 ec81416_4995_1_273 (ec81416_4995_1_2360 i k) (ec81416_4995_1_2778 i k)

private theorem ec81416_4995_1_2916 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) ec81416_4995_1_49 ec81416_4995_1_505 :=
  fun (i : Nat) ↦ ec81416_4995_1_2580 i ec81416_4995_1_49 (ec81416_4995_1_2281 i) ec81416_4995_1_505 (ec81416_4995_1_2802 i)

private theorem ec81416_4995_1_2919 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_194 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2499 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961786114068)) (ec81416_4995_1_2827 i)

private theorem ec81416_4995_1_2933 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_180 (ec81416_4995_1_2655 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i)

private theorem ec81416_4995_1_2954 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_58 ec81416_4995_1_457 :=
  fun (i : Nat) ↦ ec81416_4995_1_2625 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i)

private theorem ec81416_4995_1_2955 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) ec81416_4995_1_71 ec81416_4995_1_439 :=
  fun (i : Nat) ↦ ec81416_4995_1_2628 i ec81416_4995_1_71 (ec81416_4995_1_2335 i) ec81416_4995_1_439 (ec81416_4995_1_2825 i)

private theorem ec81416_4995_1_2963 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) ec81416_4995_1_53 ec81416_4995_1_410 :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2535 i k ec81416_4995_1_53 k ec81416_4995_1_410 (ec81416_4995_1_2905 i k)

private theorem ec81416_4995_1_2971 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2265 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2293 i (ec81416_4995_1_2265 i) (ec81416_4995_1_2756 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_4995_1_2245 i) (ec81416_4995_1_2237 i) (ec81416_4995_1_2262 i) (ec81416_4995_1_2728 D c i genericMarker))

private theorem ec81416_4995_1_2974 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_99 (ec81416_4995_1_2388 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i)

private theorem ec81416_4995_1_3013 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_343 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2527 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831888)) (ec81416_4995_1_2963 i k)

private theorem ec81416_4995_1_3014 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_209 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2619 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2748778545172)) (ec81416_4995_1_2955 i)

private theorem ec81416_4995_1_3048 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_11 ec81416_4995_1_476 :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i)

private theorem ec81416_4995_1_3049 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_149 (ec81416_4995_1_2470 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i)

private theorem ec81416_4995_1_3091 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_256 (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (Nat.add ec81416_4995_1_872 ec81416_4995_1_908) ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (Nat.mul (nat_lit 2097152) ec81416_4995_1_305) (ec81416_4995_1_247 ec81416_4995_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2222 D c) ec81416_4995_1_153 ec81416_4995_1_305 (nat_lit 2097152) (ec81416_4995_1_2216 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2220 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2222 D c) ec81416_4995_1_872 ec81416_4995_1_908 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2222 D c) ec81416_4995_1_808 Bool.false (nat_lit 1048575) (ec81416_4995_1_2234 D c ec81416_4995_1_270 ec81416_4995_1_741 ec81416_4995_1_409 ec81416_4995_1_488 (ec81416_4995_1_2225 D c ec81416_4995_1_153 ec81416_4995_1_351 (nat_lit 2) (ec81416_4995_1_2220 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_4995_1_741 ec81416_4995_1_270 ec81416_4995_1_969))) (ec81416_4995_1_2234 D c ec81416_4995_1_777 (ec81416_4995_1_2230 D c) ec81416_4995_1_543 ec81416_4995_1_534 (ec81416_4995_1_2225 D c ec81416_4995_1_741 ec81416_4995_1_414 (nat_lit 1048576) (ec81416_4995_1_2220 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (ec81416_4995_1_2219 D c)))) (ec81416_4995_1_2755 D c i genericMarker)

private theorem ec81416_4995_1_3104 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_325 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2646 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i)

private theorem ec81416_4995_1_3142 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_376 ec81416_4995_1_29) :=
  fun (i : Nat) ↦ ec81416_4995_1_2704 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3143 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_29 (ec81416_4995_1_2400 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3199 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2281 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_204 (ec81416_4995_1_2448 i) (Nat.add ec81416_4995_1_492 ec81416_4995_1_740) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (nat_lit 0) ec81416_4995_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2457 i)) (ec81416_4995_1_2456 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2457 i) ec81416_4995_1_492 ec81416_4995_1_740 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2457 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2265 i) (nat_lit 0) ec81416_4995_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2457 i)) (ec81416_4995_1_2464 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (ec81416_4995_1_2971 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2457 i) (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_339 ec81416_4995_1_329 (ec81416_4995_1_2456 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2457 i) (ec81416_4995_1_2279 i) ec81416_4995_1_195 (nat_lit 2) (ec81416_4995_1_2464 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i))) (ec81416_4995_1_2629 i)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2393 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2821 i))

private theorem ec81416_4995_1_3249 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_204 (ec81416_4995_1_2480 i) (Nat.add ec81416_4995_1_358 ec81416_4995_1_749) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) (nat_lit 0) ec81416_4995_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2493 i)) (ec81416_4995_1_2488 i ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2493 i) ec81416_4995_1_358 ec81416_4995_1_749 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2493 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2281 i) (nat_lit 0) ec81416_4995_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2493 i)) (ec81416_4995_1_2491 i (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2763 i)) (ec81416_4995_1_3199 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2493 i) (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_229 ec81416_4995_1_483 (ec81416_4995_1_2488 i (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2763 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2493 i) (ec81416_4995_1_2302 i) ec81416_4995_1_322 (nat_lit 2) (ec81416_4995_1_2491 i ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i))) (ec81416_4995_1_2651 i)))

private theorem ec81416_4995_1_3399 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_255 (ec81416_4995_1_2366 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (Nat.add ec81416_4995_1_1097 ec81416_4995_1_1700) ec81416_4995_1_255 (ec81416_4995_1_2366 i) (Nat.mul (nat_lit 10485753) ec81416_4995_1_572) (Nat.mul (nat_lit 5) ec81416_4995_1_462) (ec81416_4995_1_2716 i (nat_lit 10485753) (ec81416_4995_1_3142 i)) (ec81416_4995_1_2706 i (ec81416_4995_1_2335 i) ec81416_4995_1_462 (nat_lit 5) (ec81416_4995_1_2700 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i))) (nat_lit 19) ((by decide +kernel)) (ec81416_4995_1_2709 i ec81416_4995_1_1097 ec81416_4995_1_1700 Bool.true Bool.true (ec81416_4995_1_2708 i ec81416_4995_1_1026 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_281 (ec81416_4995_1_2337 i) ec81416_4995_1_664 ec81416_4995_1_699 (ec81416_4995_1_2706 i ec81416_4995_1_153 ec81416_4995_1_595 (nat_lit 20971513) (ec81416_4995_1_2700 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i))) (ec81416_4995_1_2707 i (ec81416_4995_1_2314 i) ec81416_4995_1_663 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (Nat.add ec81416_4995_1_845 ec81416_4995_1_914) ec81416_4995_1_281 (ec81416_4995_1_2337 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_373) (Nat.mul (nat_lit 10) ec81416_4995_1_609) (ec81416_4995_1_2639 i ec81416_4995_1_153 ec81416_4995_1_373 (nat_lit 20971513) (ec81416_4995_1_2618 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2635 i (ec81416_4995_1_2314 i) ec81416_4995_1_609 (nat_lit 10) (ec81416_4995_1_2631 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2621 i) ec81416_4995_1_845 ec81416_4995_1_914 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2621 i) ec81416_4995_1_281 (ec81416_4995_1_2339 i) ec81416_4995_1_463 ec81416_4995_1_550 (ec81416_4995_1_2635 i ec81416_4995_1_153 ec81416_4995_1_323 (nat_lit 20971513) (ec81416_4995_1_2631 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2639 i (ec81416_4995_1_2311 i) ec81416_4995_1_425 (nat_lit 10) (ec81416_4995_1_2618 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (Nat.add ec81416_4995_1_1053 ec81416_4995_1_1665) ec81416_4995_1_281 (ec81416_4995_1_2339 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_445) (Nat.mul (nat_lit 10) ec81416_4995_1_600) (ec81416_4995_1_2673 i (nat_lit 20971513) (ec81416_4995_1_3104 i)) (ec81416_4995_1_2662 i (ec81416_4995_1_2311 i) ec81416_4995_1_600 (nat_lit 10) (ec81416_4995_1_2652 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2667 i ec81416_4995_1_1053 ec81416_4995_1_1665 Bool.true Bool.true (ec81416_4995_1_2665 i ec81416_4995_1_970 Bool.true (nat_lit 9) (ec81416_4995_1_2666 i ec81416_4995_1_256 (ec81416_4995_1_2295 i) ec81416_4995_1_586 ec81416_4995_1_711 (ec81416_4995_1_2662 i ec81416_4995_1_153 ec81416_4995_1_449 (nat_lit 2097152) (ec81416_4995_1_2652 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i))) (ec81416_4995_1_2646 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4995_1_256 (ec81416_4995_1_2299 i) (ec81416_4995_1_2295 i) (ec81416_4995_1_3091 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2295 i) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) (ec81416_4995_1_2789 D c i genericMarker)))))) (ec81416_4995_1_2667 i ec81416_4995_1_968 ec81416_4995_1_1332 Bool.true Bool.false (ec81416_4995_1_2666 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_594 ec81416_4995_1_708 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2656 i) ec81416_4995_1_288 ec81416_4995_1_594 (ec81416_4995_1_2673 i (nat_lit 7) (ec81416_4995_1_3104 i))) (ec81416_4995_1_2664 i ec81416_4995_1_90 ec81416_4995_1_662 (nat_lit 10) (ec81416_4995_1_2646 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) ec81416_4995_1_2215) (ec81416_4995_1_2665 i ec81416_4995_1_1291 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2295 i) ec81416_4995_1_90) (ec81416_4995_1_2311 i) ec81416_4995_1_1035 ec81416_4995_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2656 i) (ec81416_4995_1_2295 i) ec81416_4995_1_90 ec81416_4995_1_701 ec81416_4995_1_660 (ec81416_4995_1_2652 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (ec81416_4995_1_2652 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) (ec81416_4995_1_2646 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2344 i) ((by decide +kernel))).1 (ec81416_4995_1_2971 D c i genericMarker)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2621 i) ec81416_4995_1_854 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2621 i) (ec81416_4995_1_2311 i) (ec81416_4995_1_2314 i) ec81416_4995_1_420 ec81416_4995_1_606 (ec81416_4995_1_2631 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i)) (ec81416_4995_1_2618 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2281 i) (ec81416_4995_1_2279 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2821 i) (ec81416_4995_1_2393 i))))))))) (ec81416_4995_1_2709 i ec81416_4995_1_1137 ec81416_4995_1_1299 Bool.true Bool.false (ec81416_4995_1_2708 i ec81416_4995_1_1058 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_632 ec81416_4995_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2693 i) ec81416_4995_1_288 ec81416_4995_1_632 (ec81416_4995_1_2716 i (nat_lit 7) (ec81416_4995_1_3142 i))) (ec81416_4995_1_2707 i ec81416_4995_1_90 ec81416_4995_1_678 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) ec81416_4995_1_2215)) (ec81416_4995_1_2708 i ec81416_4995_1_1252 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2314 i) ec81416_4995_1_90) (ec81416_4995_1_2335 i) ec81416_4995_1_1025 ec81416_4995_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2693 i) (ec81416_4995_1_2314 i) ec81416_4995_1_90 ec81416_4995_1_650 ec81416_4995_1_681 (ec81416_4995_1_2700 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i)) (ec81416_4995_1_2700 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) (ec81416_4995_1_2704 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2302 i) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2372 i) ((by decide +kernel))).1 (ec81416_4995_1_3199 D c i genericMarker))))))

private theorem ec81416_4995_1_3408 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.add ec81416_4995_1_426 ec81416_4995_1_625) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2578 i) ec81416_4995_1_286 (ec81416_4995_1_2331 i) ec81416_4995_1_426 ec81416_4995_1_625 (ec81416_4995_1_2599 i ec81416_4995_1_153 ec81416_4995_1_335 (nat_lit 687189065728) (ec81416_4995_1_2581 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525884)) (ec81416_4995_1_2916 i))) (ec81416_4995_1_2587 i (ec81416_4995_1_2302 i) ec81416_4995_1_611 (nat_lit 5) (ec81416_4995_1_2582 i ec81416_4995_1_122 (ec81416_4995_1_2302 i) (ec81416_4995_1_2348 i) (ec81416_4995_1_2583 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2748778545172) ec81416_4995_1_209 (ec81416_4995_1_2584 i) (Nat.add ec81416_4995_1_922 ec81416_4995_1_1196) ec81416_4995_1_286 (ec81416_4995_1_2331 i) (Nat.mul (nat_lit 687189065728) ec81416_4995_1_309) (Nat.mul (nat_lit 5) ec81416_4995_1_615) (ec81416_4995_1_2650 i (nat_lit 687189065728) (ec81416_4995_1_3014 i)) (ec81416_4995_1_2636 i (ec81416_4995_1_2302 i) ec81416_4995_1_615 (nat_lit 5) (ec81416_4995_1_2632 i ec81416_4995_1_117 (ec81416_4995_1_2302 i) (ec81416_4995_1_2395 i) (ec81416_4995_1_2624 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2627 i) ec81416_4995_1_922 ec81416_4995_1_1196 Bool.true Bool.true (ec81416_4995_1_2638 i ec81416_4995_1_865 Bool.true (nat_lit 65535) (ec81416_4995_1_2634 i ec81416_4995_1_255 (ec81416_4995_1_2366 i) ec81416_4995_1_509 ec81416_4995_1_579 (ec81416_4995_1_2636 i ec81416_4995_1_153 ec81416_4995_1_356 (nat_lit 10485753) (ec81416_4995_1_2632 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2748778545172)) (ec81416_4995_1_2955 i))) (ec81416_4995_1_2637 i (ec81416_4995_1_2335 i) ec81416_4995_1_520 (nat_lit 5) (ec81416_4995_1_2619 i ec81416_4995_1_71 (ec81416_4995_1_2335 i) ec81416_4995_1_439 (ec81416_4995_1_2825 i))) (ec81416_4995_1_3399 D c i genericMarker))) (ec81416_4995_1_2638 i ec81416_4995_1_1159 Bool.true (nat_lit 4) (ec81416_4995_1_2634 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4995_1_2335 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2302 i) ec81416_4995_1_292) ec81416_4995_1_585 ec81416_4995_1_835 (ec81416_4995_1_2636 i (ec81416_4995_1_2335 i) ec81416_4995_1_472 (nat_lit 65536) (ec81416_4995_1_2632 i ec81416_4995_1_71 (ec81416_4995_1_2335 i) ec81416_4995_1_439 (ec81416_4995_1_2825 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2627 i) (ec81416_4995_1_2302 i) ec81416_4995_1_292 ec81416_4995_1_565 ec81416_4995_1_428 (ec81416_4995_1_2619 i ec81416_4995_1_117 (ec81416_4995_1_2302 i) (ec81416_4995_1_2395 i) (ec81416_4995_1_2624 i)) (ec81416_4995_1_2650 i (nat_lit 1048576) (ec81416_4995_1_3014 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2302 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) (ec81416_4995_1_3249 D c i genericMarker)))))))

private theorem ec81416_4995_1_3411 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_898) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2598 i ec81416_4995_1_898 Bool.true (nat_lit 1) (ec81416_4995_1_3408 D c i genericMarker)

private theorem ec81416_4995_1_3412 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) ec81416_4995_1_958 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.add ec81416_4995_1_962 ec81416_4995_1_958) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2578 i) ec81416_4995_1_962 ec81416_4995_1_958 Bool.true Bool.false (ec81416_4995_1_3411 D c i genericMarker)

private theorem ec81416_4995_1_3426 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2578 i) (Nat.add ec81416_4995_1_962 ec81416_4995_1_958) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3412 D c i genericMarker (ec81416_4995_1_2598 i ec81416_4995_1_883 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2578 i) (ec81416_4995_1_2324 i) (ec81416_4995_1_2281 i) ec81416_4995_1_657 ec81416_4995_1_419 (ec81416_4995_1_2599 i (ec81416_4995_1_2302 i) ec81416_4995_1_544 (nat_lit 2) (ec81416_4995_1_2581 i ec81416_4995_1_122 (ec81416_4995_1_2302 i) (ec81416_4995_1_2348 i) (ec81416_4995_1_2583 i))) (ec81416_4995_1_2582 i ec81416_4995_1_49 (ec81416_4995_1_2281 i) ec81416_4995_1_505 (ec81416_4995_1_2802 i)) (ec81416_4995_1_2651 i)))

private theorem ec81416_4995_1_3439 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_257 (ec81416_4995_1_2308 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5497512525884) ec81416_4995_1_224 (ec81416_4995_1_2512 i) (Nat.add ec81416_4995_1_962 ec81416_4995_1_958) ec81416_4995_1_257 (ec81416_4995_1_2308 i) (Nat.mul (nat_lit 1374378131456) ec81416_4995_1_330) (Nat.mul (nat_lit 5) ec81416_4995_1_453) (ec81416_4995_1_2587 i ec81416_4995_1_153 ec81416_4995_1_330 (nat_lit 1374378131456) (ec81416_4995_1_2582 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525884)) (ec81416_4995_1_2916 i))) (ec81416_4995_1_2599 i (ec81416_4995_1_2281 i) ec81416_4995_1_453 (nat_lit 5) (ec81416_4995_1_2581 i ec81416_4995_1_49 (ec81416_4995_1_2281 i) ec81416_4995_1_505 (ec81416_4995_1_2802 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3426 D c i genericMarker)

private theorem ec81416_4995_1_3451 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2476 i) (Nat.add ec81416_4995_1_434 ec81416_4995_1_566) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2476 i) ec81416_4995_1_257 (ec81416_4995_1_2308 i) ec81416_4995_1_434 ec81416_4995_1_566 (ec81416_4995_1_2490 i ec81416_4995_1_153 ec81416_4995_1_369 (nat_lit 1374378131456) (ec81416_4995_1_2483 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525864)) (ec81416_4995_1_2856 i))) (ec81416_4995_1_2502 i (ec81416_4995_1_2281 i) ec81416_4995_1_515 (nat_lit 5) (ec81416_4995_1_2484 i ec81416_4995_1_35 (ec81416_4995_1_2281 i) ec81416_4995_1_444 (ec81416_4995_1_2754 i))) (ec81416_4995_1_3439 D c i genericMarker)

private theorem ec81416_4995_1_3453 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2476 i) ec81416_4995_1_917 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2476 i) (Nat.add ec81416_4995_1_857 ec81416_4995_1_917) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2476 i) ec81416_4995_1_857 ec81416_4995_1_917 Bool.true Bool.false (ec81416_4995_1_3451 D c i genericMarker)

private theorem ec81416_4995_1_3470 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2476 i) (Nat.add ec81416_4995_1_857 ec81416_4995_1_917) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3453 D c i genericMarker (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2476 i) ec81416_4995_1_833 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2476 i) (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) ec81416_4995_1_422 ec81416_4995_1_536 (ec81416_4995_1_2483 i ec81416_4995_1_35 (ec81416_4995_1_2281 i) ec81416_4995_1_444 (ec81416_4995_1_2754 i)) (ec81416_4995_1_2484 i ec81416_4995_1_126 (ec81416_4995_1_2297 i) (ec81416_4995_1_2310 i) (ec81416_4995_1_2467 i)) (ec81416_4995_1_2821 i)))

private theorem ec81416_4995_1_3478 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_257 (ec81416_4995_1_2326 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_362 (ec81416_4995_1_2458 i) ec81416_4995_1_1386 ec81416_4995_1_257 (ec81416_4995_1_2326 i) ec81416_4995_1_431 ec81416_4995_1_638 (ec81416_4995_1_2502 i ec81416_4995_1_153 ec81416_4995_1_300 (nat_lit 1374378131456) (ec81416_4995_1_2484 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525864)) (ec81416_4995_1_2856 i))) (ec81416_4995_1_2490 i (ec81416_4995_1_2297 i) ec81416_4995_1_548 (nat_lit 5) (ec81416_4995_1_2483 i ec81416_4995_1_126 (ec81416_4995_1_2297 i) (ec81416_4995_1_2310 i) (ec81416_4995_1_2467 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3470 D c i genericMarker)

private theorem ec81416_4995_1_3483 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2466 i) (Nat.add ec81416_4995_1_434 ec81416_4995_1_566) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2466 i) ec81416_4995_1_257 (ec81416_4995_1_2326 i) ec81416_4995_1_434 ec81416_4995_1_566 (ec81416_4995_1_2489 i ec81416_4995_1_153 ec81416_4995_1_369 (nat_lit 1374378131456) (ec81416_4995_1_2479 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525864)) (ec81416_4995_1_2861 i))) (ec81416_4995_1_2503 i (ec81416_4995_1_2297 i) ec81416_4995_1_515 (nat_lit 5) (ec81416_4995_1_2481 i ec81416_4995_1_35 (ec81416_4995_1_2297 i) ec81416_4995_1_444 (ec81416_4995_1_2757 i))) (ec81416_4995_1_3478 D c i genericMarker)

private theorem ec81416_4995_1_3484 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2466 i) ec81416_4995_1_917 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2466 i) (Nat.add ec81416_4995_1_857 ec81416_4995_1_917) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2466 i) ec81416_4995_1_857 ec81416_4995_1_917 Bool.true Bool.false (ec81416_4995_1_3483 D c i genericMarker)

private theorem ec81416_4995_1_3487 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2466 i) (Nat.add ec81416_4995_1_857 ec81416_4995_1_917) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3484 D c i genericMarker (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2466 i) ec81416_4995_1_833 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2466 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) ec81416_4995_1_422 ec81416_4995_1_536 (ec81416_4995_1_2479 i ec81416_4995_1_35 (ec81416_4995_1_2297 i) ec81416_4995_1_444 (ec81416_4995_1_2757 i)) (ec81416_4995_1_2481 i ec81416_4995_1_126 (ec81416_4995_1_2279 i) (ec81416_4995_1_2333 i) (ec81416_4995_1_2485 i)) (ec81416_4995_1_2393 i)))

private theorem ec81416_4995_1_3498 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_257 (ec81416_4995_1_2306 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_362 (ec81416_4995_1_2460 i) ec81416_4995_1_1386 ec81416_4995_1_257 (ec81416_4995_1_2306 i) ec81416_4995_1_431 ec81416_4995_1_638 (ec81416_4995_1_2503 i ec81416_4995_1_153 ec81416_4995_1_300 (nat_lit 1374378131456) (ec81416_4995_1_2481 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497512525864)) (ec81416_4995_1_2861 i))) (ec81416_4995_1_2489 i (ec81416_4995_1_2279 i) ec81416_4995_1_548 (nat_lit 5) (ec81416_4995_1_2479 i ec81416_4995_1_126 (ec81416_4995_1_2279 i) (ec81416_4995_1_2333 i) (ec81416_4995_1_2485 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3487 D c i genericMarker)

private theorem ec81416_4995_1_3519 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) (Nat.add ec81416_4995_1_486 ec81416_4995_1_605) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2531 i) ec81416_4995_1_257 (ec81416_4995_1_2306 i) ec81416_4995_1_486 ec81416_4995_1_605 (ec81416_4995_1_2574 i ec81416_4995_1_153 ec81416_4995_1_318 (nat_lit 1374378131456) (ec81416_4995_1_2521 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051708)) (ec81416_4995_1_2904 i))) (ec81416_4995_1_2567 i (ec81416_4995_1_2279 i) ec81416_4995_1_513 (nat_lit 5) (ec81416_4995_1_2550 i ec81416_4995_1_30 (ec81416_4995_1_2279 i) ec81416_4995_1_421 (ec81416_4995_1_2784 i))) (ec81416_4995_1_3498 D c i genericMarker)

private theorem ec81416_4995_1_3520 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_852) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2575 i ec81416_4995_1_852 Bool.true (nat_lit 1) (ec81416_4995_1_3519 D c i genericMarker)

private theorem ec81416_4995_1_3522 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) ec81416_4995_1_960 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) (Nat.add ec81416_4995_1_923 ec81416_4995_1_960) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2531 i) ec81416_4995_1_923 ec81416_4995_1_960 Bool.true Bool.false (ec81416_4995_1_3520 D c i genericMarker)

private theorem ec81416_4995_1_3532 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2531 i) (Nat.add ec81416_4995_1_923 ec81416_4995_1_960) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3522 D c i genericMarker (ec81416_4995_1_2575 i ec81416_4995_1_907 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2531 i) (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) ec81416_4995_1_558 ec81416_4995_1_541 (ec81416_4995_1_2574 i (ec81416_4995_1_2279 i) ec81416_4995_1_456 (nat_lit 2) (ec81416_4995_1_2521 i ec81416_4995_1_30 (ec81416_4995_1_2279 i) ec81416_4995_1_421 (ec81416_4995_1_2784 i))) (ec81416_4995_1_2550 i ec81416_4995_1_136 (ec81416_4995_1_2265 i) (ec81416_4995_1_2346 i) (ec81416_4995_1_2552 i)) (ec81416_4995_1_2629 i)))

private theorem ec81416_4995_1_3540 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_253 (ec81416_4995_1_2301 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10995025051708) ec81416_4995_1_190 (ec81416_4995_1_2498 i) (Nat.add ec81416_4995_1_923 ec81416_4995_1_960) ec81416_4995_1_253 (ec81416_4995_1_2301 i) (Nat.mul (nat_lit 2748756262912) ec81416_4995_1_342) (Nat.mul (nat_lit 5) ec81416_4995_1_616) (ec81416_4995_1_2567 i ec81416_4995_1_153 ec81416_4995_1_342 (nat_lit 2748756262912) (ec81416_4995_1_2550 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051708)) (ec81416_4995_1_2904 i))) (ec81416_4995_1_2574 i (ec81416_4995_1_2265 i) ec81416_4995_1_616 (nat_lit 5) (ec81416_4995_1_2521 i ec81416_4995_1_136 (ec81416_4995_1_2265 i) (ec81416_4995_1_2346 i) (ec81416_4995_1_2552 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3532 D c i genericMarker)

private theorem ec81416_4995_1_3544 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2511 i) (Nat.add ec81416_4995_1_427 ec81416_4995_1_631) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2511 i) ec81416_4995_1_253 (ec81416_4995_1_2301 i) ec81416_4995_1_427 ec81416_4995_1_631 (ec81416_4995_1_2525 i ec81416_4995_1_153 ec81416_4995_1_364 (nat_lit 2748756262912) (ec81416_4995_1_2513 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051688)) (ec81416_4995_1_2872 i))) (ec81416_4995_1_2541 i (ec81416_4995_1_2265 i) ec81416_4995_1_607 (nat_lit 5) (ec81416_4995_1_2514 i ec81416_4995_1_106 (ec81416_4995_1_2265 i) (ec81416_4995_1_2330 i) (ec81416_4995_1_2517 i))) (ec81416_4995_1_3540 D c i genericMarker)

private theorem ec81416_4995_1_3545 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2511 i) ec81416_4995_1_913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2511 i) (Nat.add ec81416_4995_1_877 ec81416_4995_1_913) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2511 i) ec81416_4995_1_877 ec81416_4995_1_913 Bool.true Bool.false (ec81416_4995_1_3544 D c i genericMarker)

private theorem ec81416_4995_1_3558 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2511 i) (Nat.add ec81416_4995_1_877 ec81416_4995_1_913) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3545 D c i genericMarker (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2511 i) ec81416_4995_1_856 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2511 i) (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) ec81416_4995_1_547 ec81416_4995_1_484 (ec81416_4995_1_2513 i ec81416_4995_1_106 (ec81416_4995_1_2265 i) (ec81416_4995_1_2330 i) (ec81416_4995_1_2517 i)) (ec81416_4995_1_2514 i ec81416_4995_1_65 (ec81416_4995_1_2272 i) ec81416_4995_1_448 (ec81416_4995_1_2765 i)) (ec81416_4995_1_2789 D c i genericMarker)))

private theorem ec81416_4995_1_3571 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_253 (ec81416_4995_1_2285 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10995025051688) ec81416_4995_1_187 (ec81416_4995_1_2482 i) (Nat.add ec81416_4995_1_877 ec81416_4995_1_913) ec81416_4995_1_253 (ec81416_4995_1_2285 i) (Nat.mul (nat_lit 2748756262912) ec81416_4995_1_340) (Nat.mul (nat_lit 5) ec81416_4995_1_430) (ec81416_4995_1_2541 i ec81416_4995_1_153 ec81416_4995_1_340 (nat_lit 2748756262912) (ec81416_4995_1_2514 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10995025051688)) (ec81416_4995_1_2872 i))) (ec81416_4995_1_2525 i (ec81416_4995_1_2272 i) ec81416_4995_1_430 (nat_lit 5) (ec81416_4995_1_2513 i ec81416_4995_1_65 (ec81416_4995_1_2272 i) ec81416_4995_1_448 (ec81416_4995_1_2765 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3558 D c i genericMarker)

private theorem ec81416_4995_1_3579 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.add ec81416_4995_1_485 ec81416_4995_1_626) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2506 i ec81416_4995_1_253 (ec81416_4995_1_2285 i) ec81416_4995_1_485 ec81416_4995_1_626 (ec81416_4995_1_2509 i ec81416_4995_1_153 ec81416_4995_1_331 (nat_lit 2748756262912) (ec81416_4995_1_2501 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961786114068)) (ec81416_4995_1_2827 i))) (ec81416_4995_1_2507 i (ec81416_4995_1_2272 i) ec81416_4995_1_555 (nat_lit 5) (ec81416_4995_1_2499 i ec81416_4995_1_100 (ec81416_4995_1_2272 i) (ec81416_4995_1_2290 i) (ec81416_4995_1_2492 i))) (ec81416_4995_1_3571 D c i genericMarker)

private theorem ec81416_4995_1_3580 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.mul (Nat.succ (nat_lit 65535)) ec81416_4995_1_903) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2508 i ec81416_4995_1_903 Bool.true (nat_lit 65535) (ec81416_4995_1_3579 D c i genericMarker)

private theorem ec81416_4995_1_3581 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) ec81416_4995_1_1195 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.add ec81416_4995_1_961 ec81416_4995_1_1195) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2500 i) ec81416_4995_1_961 ec81416_4995_1_1195 Bool.true Bool.true (ec81416_4995_1_3580 D c i genericMarker)

private theorem ec81416_4995_1_3589 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2500 i) (Nat.add ec81416_4995_1_961 ec81416_4995_1_1195) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3581 D c i genericMarker (ec81416_4995_1_2508 i ec81416_4995_1_1145 Bool.true (nat_lit 4) (ec81416_4995_1_2506 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4995_1_2272 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2245 i) ec81416_4995_1_292) ec81416_4995_1_667 ec81416_4995_1_818 (ec81416_4995_1_2509 i (ec81416_4995_1_2272 i) ec81416_4995_1_568 (nat_lit 65536) (ec81416_4995_1_2501 i ec81416_4995_1_100 (ec81416_4995_1_2272 i) (ec81416_4995_1_2290 i) (ec81416_4995_1_2492 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2500 i) (ec81416_4995_1_2245 i) ec81416_4995_1_292 ec81416_4995_1_416 ec81416_4995_1_475 (ec81416_4995_1_2499 i ec81416_4995_1_67 (ec81416_4995_1_2245 i) ec81416_4995_1_518 (ec81416_4995_1_2752 i)) (ec81416_4995_1_2523 i (nat_lit 1048576) (ec81416_4995_1_2919 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2245 i)).2.1 (ec81416_4995_1_2744 D c i genericMarker))))

private theorem ec81416_4995_1_3597 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_282 (ec81416_4995_1_2270 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 720569961786114068) ec81416_4995_1_194 (ec81416_4995_1_2443 i) (Nat.add ec81416_4995_1_961 ec81416_4995_1_1195) ec81416_4995_1_282 (ec81416_4995_1_2270 i) (Nat.mul (nat_lit 180142490440957952) ec81416_4995_1_359) (Nat.mul (nat_lit 5) ec81416_4995_1_446) (ec81416_4995_1_2523 i (nat_lit 180142490440957952) (ec81416_4995_1_2919 i)) (ec81416_4995_1_2509 i (ec81416_4995_1_2245 i) ec81416_4995_1_446 (nat_lit 5) (ec81416_4995_1_2501 i ec81416_4995_1_67 (ec81416_4995_1_2245 i) ec81416_4995_1_518 (ec81416_4995_1_2752 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3589 D c i genericMarker)

private theorem ec81416_4995_1_3602 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add ec81416_4995_1_538 ec81416_4995_1_710) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2547 i k) ec81416_4995_1_282 (ec81416_4995_1_2270 i) ec81416_4995_1_538 ec81416_4995_1_710 (ec81416_4995_1_2559 i k ec81416_4995_1_153 ec81416_4995_1_455 (nat_lit 180142490440957952) (ec81416_4995_1_3013 i k)) (ec81416_4995_1_2571 i k (ec81416_4995_1_2245 i) ec81416_4995_1_643 (nat_lit 5) (ec81416_4995_1_2524 i k ec81416_4995_1_113 (ec81416_4995_1_2245 i) (ec81416_4995_1_2251 k) (ec81416_4995_1_2787 i k))) (ec81416_4995_1_3597 D c i genericMarker)

private theorem ec81416_4995_1_3605 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) ec81416_4995_1_1331 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add ec81416_4995_1_977 ec81416_4995_1_1331) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2556 i k ec81416_4995_1_977 ec81416_4995_1_1331 Bool.true Bool.false (ec81416_4995_1_3602 D c i genericMarker k)

private theorem ec81416_4995_1_3610 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add ec81416_4995_1_977 ec81416_4995_1_1331) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3605 D c i genericMarker k (ec81416_4995_1_2565 i k ec81416_4995_1_1275 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2547 i k) (ec81416_4995_1_2268 i k) (ec81416_4995_1_2259 i k) ec81416_4995_1_947 ec81416_4995_1_683 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2547 i k) k (ec81416_4995_1_2245 i) ec81416_4995_1_562 ec81416_4995_1_642 (ec81416_4995_1_2527 i k ec81416_4995_1_53 k ec81416_4995_1_410 (ec81416_4995_1_2905 i k)) (ec81416_4995_1_2527 i k ec81416_4995_1_113 (ec81416_4995_1_2245 i) (ec81416_4995_1_2251 k) (ec81416_4995_1_2787 i k))) (ec81416_4995_1_2524 i k ec81416_4995_1_181 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2358 i k) (ec81416_4995_1_2551 i k)) (ec81416_4995_1_2250 i k)))

private theorem ec81416_4995_1_3621 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2547 i k) (Nat.add ec81416_4995_1_918 ec81416_4995_1_1668) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2556 i k ec81416_4995_1_918 ec81416_4995_1_1668 Bool.false Bool.true (ec81416_4995_1_2565 i k ec81416_4995_1_859 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2547 i k) ec81416_4995_1_153 k ec81416_4995_1_455 ec81416_4995_1_563 (ec81416_4995_1_3013 i k) (ec81416_4995_1_2524 i k ec81416_4995_1_53 k ec81416_4995_1_410 (ec81416_4995_1_2905 i k)) a)) (ec81416_4995_1_3610 D c i genericMarker k)

private theorem ec81416_4995_1_3631 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT ec81416_4995_1_269 (ec81416_4995_1_2280 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 720569961763831888) ec81416_4995_1_343 (ec81416_4995_1_2487 i k) (Nat.add ec81416_4995_1_918 ec81416_4995_1_1668) ec81416_4995_1_269 (ec81416_4995_1_2280 i k) (Nat.mul (nat_lit 180142490440957957) ec81416_4995_1_510) (Nat.mul (nat_lit 5) ec81416_4995_1_677) (ec81416_4995_1_2571 i k ec81416_4995_1_153 ec81416_4995_1_510 (nat_lit 180142490440957957) (ec81416_4995_1_2524 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831888)) (ec81416_4995_1_2963 i k))) (ec81416_4995_1_2559 i k (ec81416_4995_1_2259 i k) ec81416_4995_1_677 (nat_lit 5) (ec81416_4995_1_2527 i k ec81416_4995_1_181 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2358 i k) (ec81416_4995_1_2551 i k))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3621 D c i genericMarker k a)

private theorem ec81416_4995_1_3633 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) (Nat.add ec81416_4995_1_316 ec81416_4995_1_479) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2384 i k ec81416_4995_1_269 (ec81416_4995_1_2280 i k) ec81416_4995_1_316 ec81416_4995_1_479 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2363 i k) ec81416_4995_1_153 ec81416_4995_1_231 (nat_lit 180142490440957957) (ec81416_4995_1_2371 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 720569961763831848)) (ec81416_4995_1_2661 i k))) (ec81416_4995_1_2382 i k (ec81416_4995_1_2259 i k) ec81416_4995_1_333 (nat_lit 5) (ec81416_4995_1_2370 i k ec81416_4995_1_31 (ec81416_4995_1_2259 i k) ec81416_4995_1_521 (ec81416_4995_1_2362 i k))) (ec81416_4995_1_3631 D c i genericMarker k a)

private theorem ec81416_4995_1_3634 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) ec81416_4995_1_527 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) (Nat.add ec81416_4995_1_776 ec81416_4995_1_527) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2363 i k) ec81416_4995_1_776 ec81416_4995_1_527 Bool.true Bool.true (ec81416_4995_1_3633 D c i genericMarker k a)

private theorem ec81416_4995_1_3635 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2363 i k) (Nat.add ec81416_4995_1_776 ec81416_4995_1_527) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3634 D c i genericMarker k a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2363 i k) ec81416_4995_1_327 Bool.true (nat_lit 90070497893548036) (ec81416_4995_1_2384 i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2363 i k)) (ec81416_4995_1_2739 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_4995_1_3637 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18014398509481984) ec81416_4995_1_153) (ec81416_4995_1_2259 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 720569961763831848) ec81416_4995_1_104 (ec81416_4995_1_2317 i k) (Nat.add ec81416_4995_1_776 ec81416_4995_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18014398509481984) ec81416_4995_1_153) (ec81416_4995_1_2259 i k) (Nat.mul (nat_lit 18014398509481984) ec81416_4995_1_219) (ec81416_4995_1_175 ec81416_4995_1_31) (ec81416_4995_1_2382 i k ec81416_4995_1_153 ec81416_4995_1_219 (nat_lit 18014398509481984) (ec81416_4995_1_2739 i k)) (ec81416_4995_1_2371 i k ec81416_4995_1_31 (ec81416_4995_1_2259 i k) ec81416_4995_1_521 (ec81416_4995_1_2362 i k)) (nat_lit 4) ((by decide +kernel)) (ec81416_4995_1_3635 D c i genericMarker k a)

private theorem ec81416_4995_1_3638 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 54) ec81416_4995_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2259 i k)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_92 (nat_lit 54) (nat_lit 0) ec81416_4995_1_153 (ec81416_4995_1_2259 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec81416_4995_1_3637 D c i genericMarker k a)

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

private theorem ec81416_4995_1_3650 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) (Nat.add (nat_lit 0) ec81416_4995_1_241) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2614 i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2276 i k) (nat_lit 0) ec81416_4995_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2614 i k)) (ec81416_4995_1_2609 i k (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec81416_4995_1_2813 i k)) (ec81416_4995_1_3648 D c i genericMarker k a)

private theorem ec81416_4995_1_3651 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) (Nat.mul (Nat.succ (nat_lit 19)) ec81416_4995_1_341) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2614 i k) ec81416_4995_1_341 Bool.true (nat_lit 19) (ec81416_4995_1_3650 D c i genericMarker k a)

private theorem ec81416_4995_1_3653 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) ec81416_4995_1_738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) (Nat.add ec81416_4995_1_525 ec81416_4995_1_738) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2614 i k) ec81416_4995_1_525 ec81416_4995_1_738 Bool.true Bool.false (ec81416_4995_1_3651 D c i genericMarker k a)

private theorem ec81416_4995_1_3655 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2614 i k) (Nat.add ec81416_4995_1_525 ec81416_4995_1_738) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3653 D c i genericMarker k a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2614 i k) (ec81416_4995_1_2320 i k) (ec81416_4995_1_2321 i k) ec81416_4995_1_367 ec81416_4995_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2614 i k) (ec81416_4995_1_2276 i k) ec81416_4995_1_234 (nat_lit 20) (ec81416_4995_1_2604 i k (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec81416_4995_1_2813 i k))) (ec81416_4995_1_2609 i k ec81416_4995_1_20 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2367 i k) (ec81416_4995_1_2610 i k)) (ec81416_4995_1_2376 i k))

private theorem ec81416_4995_1_3658 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2321 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84) ec81416_4995_1_120 (ec81416_4995_1_2561 i k) (Nat.add ec81416_4995_1_525 ec81416_4995_1_738) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2321 i k) (nat_lit 0) (ec81416_4995_1_178 ec81416_4995_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2614 i k)) (ec81416_4995_1_2604 i k ec81416_4995_1_20 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2367 i k) (ec81416_4995_1_2610 i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_3655 D c i genericMarker k a)

private theorem ec81416_4995_1_3660 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2321 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2272 i))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2321 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec81416_4995_1_2272 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2332 i k (ec81416_4995_1_2272 i) (ec81416_4995_1_3658 D c i genericMarker k a)

private theorem ec81416_4995_1_3661 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (ec81416_4995_1_2328 i) (ec81416_4995_1_2353 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2321 i k) (ec81416_4995_1_2300 i) → False :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2321 i k) (ec81416_4995_1_2300 i)) (ec81416_4995_1_2353 i k) (ec81416_4995_1_2328 i) (ec81416_4995_1_3660 D c i genericMarker k a)

private theorem ec81416_4995_1_3954_q846_oai :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (ec81416_4995_1_2328 i) (ec81416_4995_1_2353 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2321 i k) (ec81416_4995_1_2300 i) → False :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3661 D c i genericMarker k a

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3954_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3954_q846_oai
