-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4338_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:20:10.779969+00:00
-- url     : https://prove2.me/submissions/9190ac2a-342d-4613-adc0-3285791da3e2

import Lean
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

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

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem weak_mul {x y : ℝ} (hy : 1 ≤ y) :
    L b (x * y) ≤ L b x + L b y := by
  by_cases e : x = 0
  · have := L_le (b := b) zero_lt_one hy
    rw [e, zero_mul]
    rw [log_one_rule] at this
    exact le_add_of_nonneg_right this
  · exact (L_mul e (zero_lt_one.trans_le hy).ne').le

theorem weak_mul_rules (b : Bool) (x y : ℝ) :
    (1 ≤ y → L b (x * y) ≤ L b x +ₗ L b y) ∧
    (1 ≤ x → L b (x * y) ≤ L b x +ₗ L b y) :=
  ⟨weak_mul, fun h => by rw [RealTerm.add, add_comm, mul_comm]; exact weak_mul h⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

section Natural
variable (m n : ℕ)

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

theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

variable (p : Params)

private theorem ec53995_1246_1_15 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_1246_1_11) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_1246_1_11 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_1246_1_11

private theorem ec53995_1246_1_32 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_1246_1_11) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_1246_1_11 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_1246_1_63 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1246_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49

private theorem ec53995_1246_1_65 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 ec53995_1246_1_14 ec53995_1246_1_49 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49

private theorem ec53995_1246_1_68 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1246_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49

private theorem ec53995_1246_1_111 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 ec53995_1246_1_1 ec53995_1246_1_34 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 ec53995_1246_1_1 ec53995_1246_1_26 ec53995_1246_1_34 ec53995_1246_1_65

private theorem ec53995_1246_1_140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170080551252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170080551252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170080551252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1246_1_52 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_141 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170080551252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170080551252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170080551252) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_52 (ec53995_1246_1_138 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170080551252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170080551252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170080551252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1246_1_52 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_154 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_26 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 (Nat.add ec53995_1246_1_36 ec53995_1246_1_40) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_26 (nat_lit 0) (ec53995_1246_1_18 ec53995_1246_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_1246_1_67) (ec53995_1246_1_63 ec53995_1246_1_1 ec53995_1246_1_26 ec53995_1246_1_34 ec53995_1246_1_65) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1246_1_67 ec53995_1246_1_36 ec53995_1246_1_40 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1246_1_67 ec53995_1246_1_27 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1246_1_67 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_17 (nat_lit 0) ec53995_1246_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_1246_1_67) (ec53995_1246_1_68 (nat_lit 1) ec53995_1246_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1246_1_111) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1246_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_1246_1_17) ec53995_1246_1_26 ec53995_1246_1_30 ec53995_1246_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1246_1_67 ec53995_1246_1_17 ec53995_1246_1_22 (nat_lit 1000000) (ec53995_1246_1_63 (nat_lit 1) ec53995_1246_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1246_1_111)) (ec53995_1246_1_68 ec53995_1246_1_1 ec53995_1246_1_26 ec53995_1246_1_34 ec53995_1246_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_1246_1_26 ec53995_1246_1_17 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_1246_1_15)))

private theorem ec53995_1246_1_155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_47 (ec53995_1246_1_136 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_47 (ec53995_1246_1_44 p) (ec53995_1246_1_136 p) (ec53995_1246_1_143 p)

private theorem ec53995_1246_1_156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_43 (ec53995_1246_1_133 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_43 (ec53995_1246_1_51 p) (ec53995_1246_1_133 p) (ec53995_1246_1_155 p)

private theorem ec53995_1246_1_157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_41 (ec53995_1246_1_132 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p)

private theorem ec53995_1246_1_158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_39 (ec53995_1246_1_130 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p)

private theorem ec53995_1246_1_159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_38 (ec53995_1246_1_127 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p)

private theorem ec53995_1246_1_160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_37 (ec53995_1246_1_123 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_37 ec53995_1246_1_7 (ec53995_1246_1_123 p) (ec53995_1246_1_159 p)

private theorem ec53995_1246_1_161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1246_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1246_1_52 ec53995_1246_1_33) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_140 p ec53995_1246_1_33 ec53995_1246_1_42 (ec53995_1246_1_116 p) (ec53995_1246_1_160 p)

private theorem ec53995_1246_1_162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_33 (ec53995_1246_1_116 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_33 ec53995_1246_1_42 (ec53995_1246_1_116 p) (ec53995_1246_1_160 p)

private theorem ec53995_1246_1_163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_29 (ec53995_1246_1_103 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_29 (ec53995_1246_1_23 p) (ec53995_1246_1_103 p) (ec53995_1246_1_162 p)

private theorem ec53995_1246_1_169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1246_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) ec53995_1246_1_7 ec53995_1246_1_112 ec53995_1246_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1246_1_142 p) ec53995_1246_1_16 ec53995_1246_1_5 ec53995_1246_1_83 ec53995_1246_1_85 (ec53995_1246_1_146 p ec53995_1246_1_6 ec53995_1246_1_81 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p))) (ec53995_1246_1_140 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p))) (ec53995_1246_1_144 p ec53995_1246_1_37 ec53995_1246_1_7 (ec53995_1246_1_123 p) (ec53995_1246_1_159 p))

private theorem ec53995_1246_1_170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_169 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec53995_1246_1_171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_70 ec53995_1246_1_74) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_148 p ec53995_1246_1_31 (ec53995_1246_1_23 p) ec53995_1246_1_70 ec53995_1246_1_74 (ec53995_1246_1_140 p ec53995_1246_1_20 ec53995_1246_1_31 (ec53995_1246_1_94 p) (ec53995_1246_1_163 p)) (ec53995_1246_1_144 p ec53995_1246_1_29 (ec53995_1246_1_23 p) (ec53995_1246_1_103 p) (ec53995_1246_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_1246_1_26 (ec53995_1246_1_13 p) (ec53995_1246_1_32 p) ec53995_1246_1_154)

private theorem ec53995_1246_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 838860543)) ec53995_1246_1_99) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_99 Bool.false (nat_lit 838860543) (ec53995_1246_1_171 p)

private theorem ec53995_1246_1_188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_110 ec53995_1246_1_117) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_110 ec53995_1246_1_117 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_108 Bool.false (nat_lit 5033163263) (ec53995_1246_1_149 p ec53995_1246_1_42 ec53995_1246_1_6 ec53995_1246_1_76 ec53995_1246_1_82 (ec53995_1246_1_161 p) (ec53995_1246_1_144 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53995_1246_1_147 p ec53995_1246_1_115 Bool.false (nat_lit 838860543) (ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_1246_1_8) ec53995_1246_1_5 ec53995_1246_1_88 ec53995_1246_1_84 (ec53995_1246_1_146 p ec53995_1246_1_8 ec53995_1246_1_86 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (ec53995_1246_1_144 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))))

private theorem ec53995_1246_1_191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_114 ec53995_1246_1_101) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_114 ec53995_1246_1_101 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_113 Bool.false (nat_lit 19660793) (ec53995_1246_1_148 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_1246_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_1246_1_8) ec53995_1246_1_78 ec53995_1246_1_90 (ec53995_1246_1_146 p ec53995_1246_1_42 ec53995_1246_1_76 (nat_lit 594) (ec53995_1246_1_161 p)) (ec53995_1246_1_150 p ec53995_1246_1_8 ec53995_1246_1_87 (nat_lit 256) (ec53995_1246_1_144 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)) (ec53995_1246_1_175 p)

variable (η : ℝ) {C : Type}

variable {η}

variable (η)

variable {η}

private theorem ec53995_4367_1_22 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_4367_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_4367_1_14 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4367_1_14

private theorem ec53995_4367_1_23 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_12 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4367_1_12 p)

private theorem ec53995_4367_1_35 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec53995_4367_1_37 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec53995_4367_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec53995_4367_1_13) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53995_4367_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

private theorem ec53995_4367_1_46 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_4367_1_14) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_4367_1_14 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_4367_1_58 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53995_4367_1_54 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53995_4367_1_54 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53995_4367_1_54 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec53995_4367_1_60 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_59 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_59 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4367_1_59 p)

private theorem ec53995_4367_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53995_4367_1_36 (ec53995_4367_1_11 p)) (ec53995_4367_1_11 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53995_4367_1_36 (ec53995_4367_1_11 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4367_1_13)

private theorem ec53995_4367_1_78 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LT.lt Real Real.instLT (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LE.le Real Real.instLE (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_12 p) → @LE.le Real Real.instLE (ec53995_4367_1_12 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4367_1_65 p) → @LE.le Real Real.instLE (ec53995_4367_1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53995_4367_1_12 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53995_4367_1_65 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4367_1_12 p) (ec53995_4367_1_65 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53995_4367_1_12 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53995_4367_1_65 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec53995_4367_1_12 p) (ec53995_4367_1_65 p)

private theorem ec53995_4367_1_85 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 ec53995_4367_1_17 ec53995_4367_1_72 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72

private theorem ec53995_4367_1_89 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72

private theorem ec53995_4367_1_91 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4367_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72

private theorem ec53995_4367_1_109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4367_1_16 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)

private theorem ec53995_4367_1_111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_16 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)

private theorem ec53995_4367_1_112 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) ec53995_4367_1_16 (ec53995_4367_1_98 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p)

private theorem ec53995_4367_1_142 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 ec53995_4367_1_1 ec53995_4367_1_47 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 ec53995_4367_1_1 ec53995_4367_1_38 ec53995_4367_1_47 ec53995_4367_1_85

private theorem ec53995_4367_1_162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) ec53995_4367_1_2 (ec53995_4367_1_75 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) ec53995_4367_1_2 (ec53995_4367_1_11 p) (ec53995_4367_1_75 p) (ec53995_4367_1_112 p)

private theorem ec53995_4367_1_186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)

private theorem ec53995_4367_1_187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_81 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)

private theorem ec53995_4367_1_189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_81 (ec53995_4367_1_185 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)

private theorem ec53995_4367_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4367_1_81 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)

private theorem ec53995_4367_1_191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4367_1_188 p)

private theorem ec53995_4367_1_201 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_38 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_4367_1_17 ec53995_4367_1_72 (Nat.add ec53995_4367_1_52 ec53995_4367_1_62) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_38 (nat_lit 0) (ec53995_4367_1_25 ec53995_4367_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4367_1_87) (ec53995_4367_1_89 ec53995_4367_1_1 ec53995_4367_1_38 ec53995_4367_1_47 ec53995_4367_1_85) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4367_1_87 ec53995_4367_1_52 ec53995_4367_1_62 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4367_1_87 ec53995_4367_1_39 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4367_1_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_18 (nat_lit 0) ec53995_4367_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4367_1_87) (ec53995_4367_1_91 (nat_lit 1) ec53995_4367_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4367_1_142) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4367_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_4367_1_18) ec53995_4367_1_38 ec53995_4367_1_43 ec53995_4367_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4367_1_87 ec53995_4367_1_18 ec53995_4367_1_29 (nat_lit 1000000) (ec53995_4367_1_89 (nat_lit 1) ec53995_4367_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4367_1_142)) (ec53995_4367_1_91 ec53995_4367_1_1 ec53995_4367_1_38 ec53995_4367_1_47 ec53995_4367_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_4367_1_38 ec53995_4367_1_18 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_4367_1_22)))

private theorem ec53995_4367_1_202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_10 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_38 (ec53995_4367_1_10 p) ec53995_4367_1_201 (ec53995_4367_1_46 p)

private theorem ec53995_4367_1_203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_12 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_10 p) (ec53995_4367_1_12 p) (ec53995_4367_1_202 p) (ec53995_4367_1_35 p)

private theorem ec53995_4367_1_204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_77 (ec53995_4367_1_184 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_77 (ec53995_4367_1_31 p) (ec53995_4367_1_184 p) (ec53995_4367_1_189 p)

private theorem ec53995_4367_1_205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_74 (ec53995_4367_1_182 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_74 ec53995_4367_1_45 (ec53995_4367_1_182 p) (ec53995_4367_1_204 p)

private theorem ec53995_4367_1_206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_71 (ec53995_4367_1_181 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_71 ec53995_4367_1_7 (ec53995_4367_1_181 p) (ec53995_4367_1_205 p)

private theorem ec53995_4367_1_207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4367_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_81 ec53995_4367_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_187 p ec53995_4367_1_71 ec53995_4367_1_7 (ec53995_4367_1_181 p) (ec53995_4367_1_205 p)

private theorem ec53995_4367_1_208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_67 (ec53995_4367_1_178 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_67 (ec53995_4367_1_32 p) (ec53995_4367_1_178 p) (ec53995_4367_1_206 p)

private theorem ec53995_4367_1_209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_63 (ec53995_4367_1_177 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_63 (ec53995_4367_1_68 p) (ec53995_4367_1_177 p) (ec53995_4367_1_208 p)

private theorem ec53995_4367_1_210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_57 (ec53995_4367_1_173 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_57 (ec53995_4367_1_96 p) (ec53995_4367_1_173 p) (ec53995_4367_1_209 p)

private theorem ec53995_4367_1_211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_56 (ec53995_4367_1_166 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_56 (ec53995_4367_1_90 p) (ec53995_4367_1_166 p) (ec53995_4367_1_210 p)

private theorem ec53995_4367_1_212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_53 (ec53995_4367_1_163 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_53 (ec53995_4367_1_33 p) (ec53995_4367_1_163 p) (ec53995_4367_1_211 p)

private theorem ec53995_4367_1_213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_48 (ec53995_4367_1_155 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_48 ec53995_4367_1_6 (ec53995_4367_1_155 p) (ec53995_4367_1_212 p)

private theorem ec53995_4367_1_214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_41 (ec53995_4367_1_143 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_41 ec53995_4367_1_9 (ec53995_4367_1_143 p) (ec53995_4367_1_213 p)

private theorem ec53995_4367_1_215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4367_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4367_1_81 ec53995_4367_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_187 p ec53995_4367_1_26 ec53995_4367_1_66 (ec53995_4367_1_130 p) (ec53995_4367_1_214 p)

private theorem ec53995_4367_1_216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_26 (ec53995_4367_1_130 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_26 ec53995_4367_1_66 (ec53995_4367_1_130 p) (ec53995_4367_1_214 p)

private theorem ec53995_4367_1_217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_15 (ec53995_4367_1_118 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_15 ec53995_4367_1_8 (ec53995_4367_1_118 p) (ec53995_4367_1_216 p)

private theorem ec53995_4367_1_218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) ec53995_4367_1_0 (ec53995_4367_1_94 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_186 p ec53995_4367_1_0 ec53995_4367_1_18 (ec53995_4367_1_94 p) (ec53995_4367_1_217 p)

private theorem ec53995_4367_1_219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 2677)) ec53995_4367_1_99) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_99 Bool.true (nat_lit 2677) (ec53995_4367_1_197 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4367_1_18 (nat_lit 0) ec53995_4367_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4367_1_188 p)) (ec53995_4367_1_190 p ec53995_4367_1_0 ec53995_4367_1_18 (ec53995_4367_1_94 p) (ec53995_4367_1_217 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec53995_4367_1_220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_103 ec53995_4367_1_136) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_103 ec53995_4367_1_136 Bool.true Bool.false (ec53995_4367_1_219 p)

private theorem ec53995_4367_1_221 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_45 ec53995_4367_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_97 ec53995_4367_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p ec53995_4367_1_8 ec53995_4367_1_45 ec53995_4367_1_97 ec53995_4367_1_131 (ec53995_4367_1_187 p ec53995_4367_1_15 ec53995_4367_1_8 (ec53995_4367_1_118 p) (ec53995_4367_1_216 p)) (ec53995_4367_1_190 p ec53995_4367_1_74 ec53995_4367_1_45 (ec53995_4367_1_182 p) (ec53995_4367_1_204 p))

private theorem ec53995_4367_1_222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_97 ec53995_4367_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_221 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec53995_4367_1_38 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_4367_1_22)

private theorem ec53995_4367_1_223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_33 p) (ec53995_4367_1_68 p))) (Nat.add ec53995_4367_1_114 ec53995_4367_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_194 p (ec53995_4367_1_33 p) (ec53995_4367_1_68 p) ec53995_4367_1_114 ec53995_4367_1_124 (ec53995_4367_1_187 p ec53995_4367_1_53 (ec53995_4367_1_33 p) (ec53995_4367_1_163 p) (ec53995_4367_1_211 p)) (ec53995_4367_1_187 p ec53995_4367_1_63 (ec53995_4367_1_68 p) (ec53995_4367_1_177 p) (ec53995_4367_1_208 p))

private theorem ec53995_4367_1_224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4367_1_24 ec53995_4367_1_9)) (Nat.add ec53995_4367_1_129 ec53995_4367_1_106) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_194 p ec53995_4367_1_24 ec53995_4367_1_9 ec53995_4367_1_129 ec53995_4367_1_106 (ec53995_4367_1_192 p ec53995_4367_1_7 ec53995_4367_1_127 (nat_lit 6) (ec53995_4367_1_207 p)) (ec53995_4367_1_187 p ec53995_4367_1_41 ec53995_4367_1_9 (ec53995_4367_1_143 p) (ec53995_4367_1_213 p))

private theorem ec53995_4367_1_225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_90 p) (ec53995_4367_1_96 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_121 ec53995_4367_1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (ec53995_4367_1_96 p) (ec53995_4367_1_90 p) ec53995_4367_1_121 ec53995_4367_1_120 (ec53995_4367_1_187 p ec53995_4367_1_57 (ec53995_4367_1_96 p) (ec53995_4367_1_173 p) (ec53995_4367_1_209 p)) (ec53995_4367_1_190 p ec53995_4367_1_56 (ec53995_4367_1_90 p) (ec53995_4367_1_166 p) (ec53995_4367_1_210 p))

private theorem ec53995_4367_1_226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_7 ec53995_4367_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_102 ec53995_4367_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p ec53995_4367_1_66 ec53995_4367_1_7 ec53995_4367_1_102 ec53995_4367_1_128 (ec53995_4367_1_215 p) (ec53995_4367_1_190 p ec53995_4367_1_71 ec53995_4367_1_7 (ec53995_4367_1_181 p) (ec53995_4367_1_205 p))

private theorem ec53995_4367_1_227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_102 ec53995_4367_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_226 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec53995_4367_1_228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_147 Bool.false (nat_lit 127) (ec53995_4367_1_222 p)

private theorem ec53995_4367_1_229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) (ec53995_4367_1_96 p) ec53995_4367_1_122 → @Eq Real (ec53995_4367_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_33 p) (ec53995_4367_1_68 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_149 ec53995_4367_1_122) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_33 p) (ec53995_4367_1_68 p)) (ec53995_4367_1_96 p) ec53995_4367_1_149 ec53995_4367_1_122 (ec53995_4367_1_223 p)

private theorem ec53995_4367_1_230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 895)) ec53995_4367_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_148 Bool.false (nat_lit 895) (ec53995_4367_1_227 p)

private theorem ec53995_4367_1_231 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4367_1_188 p) ec53995_4367_1_8 ec53995_4367_1_100 → @Eq Real ec53995_4367_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4367_1_24 ec53995_4367_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_153 ec53995_4367_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4367_1_24 ec53995_4367_1_9) ec53995_4367_1_8 ec53995_4367_1_153 ec53995_4367_1_100 (ec53995_4367_1_224 p)

private theorem ec53995_4367_1_232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_68 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_32 p) ec53995_4367_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_158 ec53995_4367_1_123) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_32 p) ec53995_4367_1_7) (ec53995_4367_1_68 p) ec53995_4367_1_158 ec53995_4367_1_123 (ec53995_4367_1_194 p (ec53995_4367_1_32 p) ec53995_4367_1_7 ec53995_4367_1_126 ec53995_4367_1_127 (ec53995_4367_1_187 p ec53995_4367_1_67 (ec53995_4367_1_32 p) (ec53995_4367_1_178 p) (ec53995_4367_1_206 p)) (ec53995_4367_1_207 p)) (ec53995_4367_1_190 p ec53995_4367_1_63 (ec53995_4367_1_68 p) (ec53995_4367_1_177 p) (ec53995_4367_1_208 p))

private theorem ec53995_4367_1_233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_121 ec53995_4367_1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_225 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53995_4367_1_80 p) (ec53995_4367_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53995_4367_1_12 p) (ec53995_4367_1_59 p) (ec53995_4367_1_65 p) (ec53995_4367_1_80 p) (ec53995_4367_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_4367_1_51 p (ec53995_4367_1_59 p)) (ec53995_4367_1_80 p) (ec53995_4367_1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4367_1_12 p) (ec53995_4367_1_59 p) (ec53995_4367_1_61 p) (ec53995_4367_1_84 p) (ec53995_4367_1_110 p) (ec53995_4367_1_23 p) (ec53995_4367_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53995_4367_1_12 p) ec53995_4367_1_18 (ec53995_4367_1_84 p) (ec53995_4367_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53995_4367_1_84 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4367_1_59 p) (ec53995_4367_1_12 p) (ec53995_4367_1_84 p) (ec53995_4367_1_61 p) (ec53995_4367_1_110 p) (ec53995_4367_1_60 p) (ec53995_4367_1_23 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53995_4367_1_12 p) (ec53995_4367_1_84 p) ec53995_4367_1_18 (ec53995_4367_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53995_4367_1_84 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4367_1_92 p)) (ec53995_4367_1_37 p)))

private theorem ec53995_4367_1_234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_151 ec53995_4367_1_152) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_151 ec53995_4367_1_152 Bool.false Bool.false (ec53995_4367_1_230 p)

private theorem ec53995_4367_1_235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_150 Bool.false (nat_lit 127) (ec53995_4367_1_233 p)

private theorem ec53995_4367_1_236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec53995_4367_1_79 p) (ec53995_4367_1_32 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_88 ec53995_4367_1_125) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_197 p (ec53995_4367_1_79 p) (ec53995_4367_1_32 p) ec53995_4367_1_88 ec53995_4367_1_125 (ec53995_4367_1_187 p (nat_lit 1) (ec53995_4367_1_79 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33200)) (ec53995_4367_1_218 p)) (ec53995_4367_1_190 p ec53995_4367_1_67 (ec53995_4367_1_32 p) (ec53995_4367_1_178 p) (ec53995_4367_1_206 p))

private theorem ec53995_4367_1_237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_4367_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_115 ec53995_4367_1_105) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_4367_1_6) ec53995_4367_1_9 ec53995_4367_1_115 ec53995_4367_1_105 (ec53995_4367_1_192 p ec53995_4367_1_6 ec53995_4367_1_107 (nat_lit 6) (ec53995_4367_1_187 p ec53995_4367_1_48 ec53995_4367_1_6 (ec53995_4367_1_155 p) (ec53995_4367_1_212 p))) (ec53995_4367_1_190 p ec53995_4367_1_41 ec53995_4367_1_9 (ec53995_4367_1_143 p) (ec53995_4367_1_213 p))

private theorem ec53995_4367_1_238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_115 ec53995_4367_1_105) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_237 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec53995_4367_1_239 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_79 p) (ec53995_4367_1_90 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_119 ec53995_4367_1_86) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p (ec53995_4367_1_90 p) (ec53995_4367_1_79 p) ec53995_4367_1_119 ec53995_4367_1_86 (ec53995_4367_1_187 p ec53995_4367_1_56 (ec53995_4367_1_90 p) (ec53995_4367_1_166 p) (ec53995_4367_1_210 p)) (ec53995_4367_1_190 p (nat_lit 1) (ec53995_4367_1_79 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33200)) (ec53995_4367_1_218 p))

private theorem ec53995_4367_1_240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_161 ec53995_4367_1_157) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_161 ec53995_4367_1_157 Bool.false Bool.false (ec53995_4367_1_196 p ec53995_4367_1_160 Bool.false (nat_lit 127) (ec53995_4367_1_191 p ec53995_4367_1_45 (ec53995_4367_1_31 p) ec53995_4367_1_132 ec53995_4367_1_134 (ec53995_4367_1_187 p ec53995_4367_1_74 ec53995_4367_1_45 (ec53995_4367_1_182 p) (ec53995_4367_1_204 p)) (ec53995_4367_1_190 p ec53995_4367_1_77 (ec53995_4367_1_31 p) (ec53995_4367_1_184 p) (ec53995_4367_1_189 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec53995_4367_1_38 (ec53995_4367_1_10 p) (ec53995_4367_1_46 p) ec53995_4367_1_201))) (ec53995_4367_1_196 p ec53995_4367_1_156 Bool.false (nat_lit 127) (ec53995_4367_1_191 p (ec53995_4367_1_31 p) (ec53995_4367_1_33 p) ec53995_4367_1_133 ec53995_4367_1_117 (ec53995_4367_1_187 p ec53995_4367_1_77 (ec53995_4367_1_31 p) (ec53995_4367_1_184 p) (ec53995_4367_1_189 p)) (ec53995_4367_1_190 p ec53995_4367_1_53 (ec53995_4367_1_33 p) (ec53995_4367_1_163 p) (ec53995_4367_1_211 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec53995_4367_1_10 p) (ec53995_4367_1_12 p) (ec53995_4367_1_35 p) (ec53995_4367_1_202 p))))

private theorem ec53995_4367_1_241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_119 ec53995_4367_1_86) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_239 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53995_4367_1_76 p) (ec53995_4367_1_80 p) (ec53995_4367_1_58 p))

private theorem ec53995_4367_1_242 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_141 Bool.false (nat_lit 127) (ec53995_4367_1_238 p)

private theorem ec53995_4367_1_243 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_137 Bool.false (nat_lit 127) (ec53995_4367_1_241 p)

private theorem ec53995_4367_1_244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_4367_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_4367_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_104 ec53995_4367_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_191 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_4367_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_4367_1_6) ec53995_4367_1_104 ec53995_4367_1_116 (ec53995_4367_1_192 p ec53995_4367_1_66 ec53995_4367_1_102 (nat_lit 594) (ec53995_4367_1_215 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4367_1_188 p) ec53995_4367_1_6 ec53995_4367_1_108 (nat_lit 256) (ec53995_4367_1_190 p ec53995_4367_1_48 ec53995_4367_1_6 (ec53995_4367_1_155 p) (ec53995_4367_1_212 p)))

private theorem ec53995_4367_1_245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_104 ec53995_4367_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_244 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec53995_4367_1_246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_146 ec53995_4367_1_145) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_146 ec53995_4367_1_145 Bool.false Bool.false (ec53995_4367_1_242 p)

private theorem ec53995_4367_1_247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_176 ec53995_4367_1_179) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_176 ec53995_4367_1_179 Bool.false Bool.false (ec53995_4367_1_240 p)

private theorem ec53995_4367_1_248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 2)) ec53995_4367_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_139 Bool.false (nat_lit 2) (ec53995_4367_1_245 p)

private theorem ec53995_4367_1_249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_138 ec53995_4367_1_154) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_138 ec53995_4367_1_154 Bool.false Bool.false (ec53995_4367_1_243 p)

private theorem ec53995_4367_1_250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4367_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4367_1_33 p) (ec53995_4367_1_68 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_149 ec53995_4367_1_122) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_229 p (ec53995_4367_1_190 p ec53995_4367_1_57 (ec53995_4367_1_96 p) (ec53995_4367_1_173 p) (ec53995_4367_1_209 p))

private theorem ec53995_4367_1_251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_66 ec53995_4367_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_95 ec53995_4367_1_101) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_195 p ec53995_4367_1_18 ec53995_4367_1_66 ec53995_4367_1_95 ec53995_4367_1_101 (ec53995_4367_1_187 p ec53995_4367_1_0 ec53995_4367_1_18 (ec53995_4367_1_94 p) (ec53995_4367_1_217 p)) (ec53995_4367_1_190 p ec53995_4367_1_26 ec53995_4367_1_66 (ec53995_4367_1_130 p) (ec53995_4367_1_214 p))

private theorem ec53995_4367_1_252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_95 ec53995_4367_1_101) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_251 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_4367_1_66 ec53995_4367_1_18 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec53995_4367_1_253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 2677)) ec53995_4367_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_135 Bool.false (nat_lit 2677) (ec53995_4367_1_252 p)

private theorem ec53995_4367_1_254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_4367_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4367_1_24 ec53995_4367_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_153 ec53995_4367_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_231 p (ec53995_4367_1_190 p ec53995_4367_1_15 ec53995_4367_1_8 (ec53995_4367_1_118 p) (ec53995_4367_1_216 p))

private theorem ec53995_4367_1_255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_153 ec53995_4367_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_254 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec53995_4367_1_256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.mul (Nat.succ (nat_lit 127)) ec53995_4367_1_164) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_196 p ec53995_4367_1_164 Bool.false (nat_lit 127) (ec53995_4367_1_255 p)

private theorem ec53995_4367_1_257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_171 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_165 ec53995_4367_1_171) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_165 ec53995_4367_1_171 Bool.false Bool.false (ec53995_4367_1_256 p)

private theorem ec53995_4367_1_258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_151 ec53995_4367_1_152) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_234 p (ec53995_4367_1_228 p)

private theorem ec53995_4367_1_259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_103 ec53995_4367_1_136) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_220 p (ec53995_4367_1_253 p)

private theorem ec53995_4367_1_260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_138 ec53995_4367_1_154) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_249 p (ec53995_4367_1_235 p)

private theorem ec53995_4367_1_261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_174 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_172 ec53995_4367_1_174) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_172 ec53995_4367_1_174 Bool.false Bool.false (ec53995_4367_1_260 p)

private theorem ec53995_4367_1_262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_146 ec53995_4367_1_145) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_246 p (ec53995_4367_1_248 p)

private theorem ec53995_4367_1_263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_172 ec53995_4367_1_174) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_261 p (ec53995_4367_1_258 p)

private theorem ec53995_4367_1_264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_165 ec53995_4367_1_171) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_257 p (ec53995_4367_1_262 p)

private theorem ec53995_4367_1_265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) ec53995_4367_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4367_1_188 p) (Nat.add ec53995_4367_1_180 ec53995_4367_1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4367_1_193 p ec53995_4367_1_180 ec53995_4367_1_198 Bool.false Bool.false (ec53995_4367_1_264 p)

private theorem ec53995_4367_1_266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p)) → @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (ec53995_4367_1_70 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p) h).1

private theorem ec53995_4367_1_267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_11 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_76 p) (ec53995_4367_1_11 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53995_4367_1_70 p)).1 (ec53995_4367_1_266 p h)

private theorem ec53995_4367_1_268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_65 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53995_4367_1_16 (ec53995_4367_1_98 p) (Nat.add ec53995_4367_1_55 ec53995_4367_1_64) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_65 p) (nat_lit 0) (ec53995_4367_1_20 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4367_1_113 p)) (ec53995_4367_1_111 p (nat_lit 1) (ec53995_4367_1_65 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4367_1_162 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4367_1_113 p) ec53995_4367_1_55 ec53995_4367_1_64 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4367_1_113 p) ec53995_4367_1_50 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4367_1_113 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_11 p) (nat_lit 0) ec53995_4367_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4367_1_113 p)) (ec53995_4367_1_109 p ec53995_4367_1_2 (ec53995_4367_1_11 p) (ec53995_4367_1_75 p) (ec53995_4367_1_112 p)) (ec53995_4367_1_267 p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4367_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53995_4367_1_11 p)) (ec53995_4367_1_65 p) ec53995_4367_1_49 ec53995_4367_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4367_1_113 p) (ec53995_4367_1_11 p) ec53995_4367_1_42 (nat_lit 2) (ec53995_4367_1_111 p ec53995_4367_1_2 (ec53995_4367_1_11 p) (ec53995_4367_1_75 p) (ec53995_4367_1_112 p))) (ec53995_4367_1_109 p (nat_lit 1) (ec53995_4367_1_65 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4367_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53995_4367_1_65 p) (ec53995_4367_1_11 p) Bool.false (nat_lit 2) (nat_lit 0) (ec53995_4367_1_69 p))))

private theorem ec53995_4367_1_269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4367_1_70 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 33200) ec53995_4367_1_81 (ec53995_4367_1_185 p) (Nat.add ec53995_4367_1_199 ec53995_4367_1_200) (ec53995_4367_1_193 p ec53995_4367_1_199 ec53995_4367_1_200 Bool.true Bool.false (ec53995_4367_1_193 p ec53995_4367_1_175 ec53995_4367_1_183 Bool.true Bool.false (ec53995_4367_1_193 p ec53995_4367_1_144 ec53995_4367_1_159 Bool.true Bool.true (ec53995_4367_1_196 p ec53995_4367_1_140 Bool.true (nat_lit 127) (ec53995_4367_1_236 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53995_4367_1_76 p) (ec53995_4367_1_11 p) (ec53995_4367_1_266 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_80 p) (ec53995_4367_1_76 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec53995_4367_1_59 p) (ec53995_4367_1_12 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4367_1_65 p) (ec53995_4367_1_59 p) (ec53995_4367_1_268 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4367_1_59 p) (ec53995_4367_1_65 p) (ec53995_4367_1_37 p))) (ec53995_4367_1_203 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4367_1_76 p) (ec53995_4367_1_80 p) (ec53995_4367_1_58 p)))))) (ec53995_4367_1_259 p)) (ec53995_4367_1_263 p)) (ec53995_4367_1_265 p (ec53995_4367_1_247 p (ec53995_4367_1_193 p ec53995_4367_1_170 ec53995_4367_1_168 Bool.false Bool.false (ec53995_4367_1_196 p ec53995_4367_1_169 Bool.false (nat_lit 127) (ec53995_4367_1_232 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53995_4367_1_65 p) (ec53995_4367_1_11 p) Bool.false (nat_lit 2) (nat_lit 1) (ec53995_4367_1_69 p) ((by decide +kernel))).1 (ec53995_4367_1_267 p h)))) (ec53995_4367_1_196 p ec53995_4367_1_167 Bool.false (nat_lit 127) (ec53995_4367_1_250 p ((ec53995_4367_1_78 p).2.2.2.2.2.2.2.2.2.2.1 ((ec53995_4367_1_78 p).1 (ec53995_4367_1_203 p) (ec53995_4367_1_268 p h))))))))) ((by decide +kernel))

private theorem ec53995_4549_1_63 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53995_4549_1_77 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53995_4549_1_63 (nat_lit 0)

private theorem ec53995_4549_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_4549_1_89) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_4549_1_89 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4549_1_89

private theorem ec53995_4549_1_133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_112 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4549_1_112 p)

private theorem ec53995_4549_1_158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_4549_1_112 p)

private theorem ec53995_4549_1_183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4549_1_90 p)

private theorem ec53995_4549_1_218 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec53995_4549_1_225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec53995_4549_1_227 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

private theorem ec53995_4549_1_235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4549_1_110)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec53995_4549_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4549_1_110

private theorem ec53995_4549_1_246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec53995_4549_1_96 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec53995_4549_1_96) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53995_4549_1_96 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

private theorem ec53995_4549_1_250 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53995_4549_1_175), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s ec53995_4549_1_175 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53995_4549_1_175

private theorem ec53995_4549_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53995_4549_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53995_4549_1_175

private theorem ec53995_4549_1_265 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53995_4549_1_175) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53995_4549_1_175 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53995_4549_1_175

private theorem ec53995_4549_1_277 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53995_4549_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53995_4549_1_175

private theorem ec53995_4549_1_284 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_162 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_288 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_301 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec53995_4549_1_162 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_308 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53995_4549_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53995_4549_1_175

private theorem ec53995_4549_1_319 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s ec53995_4549_1_162 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_324 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4549_1_162) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_162 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec53995_4549_1_162

private theorem ec53995_4549_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_4549_1_89) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_4549_1_89 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_4549_1_432 :
    @LE.le Real Real.instLE ec53995_4549_1_222 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53995_4549_1_222 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53995_4549_1_437 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec53995_4549_1_442 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec53995_4549_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_110 ((by decide +kernel))).2

private theorem ec53995_4549_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_98 ((by decide +kernel))).2

private theorem ec53995_4549_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_108 ((by decide +kernel))).2

private theorem ec53995_4549_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_532 p).2.1

private theorem ec53995_4549_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_108)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_534 p).2.1

private theorem ec53995_4549_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_533 p).2.1

private theorem ec53995_4549_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53995_4549_1_497 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53995_4549_1_497 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53995_4549_1_497 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec53995_4549_1_574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4549_1_549 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_549 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4549_1_549 p)

private theorem ec53995_4549_1_590 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4549_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53995_4549_1_214 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_4549_1_128

private theorem ec53995_4549_1_591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (y : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) y → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_555 p C f) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_555 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53995_4549_1_555 p C f) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_555 p C f) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_555 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec53995_4549_1_555 p C f)

private theorem ec53995_4549_1_661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53995_4549_1_229 (ec53995_4549_1_90 p)) (ec53995_4549_1_90 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53995_4549_1_229 (ec53995_4549_1_90 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4549_1_96)

private theorem ec53995_4549_1_677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577

private theorem ec53995_4549_1_680 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572 ec53995_4549_1_78 ec53995_4549_1_572 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572

private theorem ec53995_4549_1_682 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577

private theorem ec53995_4549_1_683 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572

private theorem ec53995_4549_1_699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577 ec53995_4549_1_93 ec53995_4549_1_577 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577

private theorem ec53995_4549_1_705 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572

private theorem ec53995_4549_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53995_4549_1_594 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53995_4549_1_594 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1

private theorem ec53995_4549_1_718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_611 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (ec53995_4549_1_611 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_611 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4549_1_611 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_611 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_611 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_611 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4549_1_611 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_611 p) → @LE.le Real Real.instLE (ec53995_4549_1_611 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_611 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_611 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4549_1_112 p) (ec53995_4549_1_611 p)

private theorem ec53995_4549_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_183 p (ec53995_4549_1_632 p)

private theorem ec53995_4549_1_781 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_71 ec53995_4549_1_669 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_788 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_798 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_630 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_630 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_630 p) → @LE.le Real Real.instLE (ec53995_4549_1_630 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_4549_1_630 p) ec53995_4549_1_76 ((by decide +kernel))).2

private theorem ec53995_4549_1_836 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_630 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_812 p).2.1

private theorem ec53995_4549_1_861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b : Real), (@LE.le Real Real.instLE (ec53995_4549_1_838 p) b → False) → @LT.lt Real Real.instLT b (ec53995_4549_1_838 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_914 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762

private theorem ec53995_4549_1_916 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762 ec53995_4549_1_176 ec53995_4549_1_762 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762

private theorem ec53995_4549_1_917 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_176 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762

private theorem ec53995_4549_1_920 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_176 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762

private theorem ec53995_4549_1_924 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_915 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_915 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_915 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_915

private theorem ec53995_4549_1_933 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_915 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4549_1_915

private theorem ec53995_4549_1_948 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 ec53995_4549_1_186 ec53995_4549_1_797 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797

private theorem ec53995_4549_1_950 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_838 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_838 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 17) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53995_4549_1_838 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 17) y) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_77 (nat_lit 17) (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_954 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797

private theorem ec53995_4549_1_957 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797

private theorem ec53995_4549_1_960 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797

private theorem ec53995_4549_1_961 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_945 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_945 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_945

private theorem ec53995_4549_1_964 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_945 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_945 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_945

private theorem ec53995_4549_1_972 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_945 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_945 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_945

private theorem ec53995_4549_1_994 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867

private theorem ec53995_4549_1_997 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_99 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p)

private theorem ec53995_4549_1_998 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867 ec53995_4549_1_87 ec53995_4549_1_867 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867

private theorem ec53995_4549_1_999 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_99 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p)

private theorem ec53995_4549_1_1000 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p) ec53995_4549_1_99 (ec53995_4549_1_864 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p)

private theorem ec53995_4549_1_1003 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867

private theorem ec53995_4549_1_1029 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905

private theorem ec53995_4549_1_1030 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905

private theorem ec53995_4549_1_1032 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907

private theorem ec53995_4549_1_1033 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907 ec53995_4549_1_88 ec53995_4549_1_907 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907

private theorem ec53995_4549_1_1034 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907

private theorem ec53995_4549_1_1036 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 ec53995_4549_1_111 ec53995_4549_1_905 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905

private theorem ec53995_4549_1_1050 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1038 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1038 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1038

private theorem ec53995_4549_1_1052 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1038 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1038 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1038

private theorem ec53995_4549_1_1064 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_162 d) :=
  ec53995_4549_1_324 ec53995_4549_1_899

private theorem ec53995_4549_1_1065 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 ec53995_4549_1_162 ec53995_4549_1_899 :=
  ec53995_4549_1_319 ec53995_4549_1_899

private theorem ec53995_4549_1_1071 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_162 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_284 (ec53995_4549_1_882 p)

private theorem ec53995_4549_1_1073 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_162 d) :=
  ec53995_4549_1_284 ec53995_4549_1_899

private theorem ec53995_4549_1_1074 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) ec53995_4549_1_162 (ec53995_4549_1_882 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_319 (ec53995_4549_1_882 p)

private theorem ec53995_4549_1_1077 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_288 (ec53995_4549_1_882 p)

private theorem ec53995_4549_1_1078 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_162 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_324 (ec53995_4549_1_882 p)

private theorem ec53995_4549_1_1079 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 d t :=
  ec53995_4549_1_288 ec53995_4549_1_899

private theorem ec53995_4549_1_1086 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1069

private theorem ec53995_4549_1_1094 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1069 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1069

private theorem ec53995_4549_1_1097 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1068 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1068 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1068 p)

private theorem ec53995_4549_1_1098 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1068 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1068 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1068 p)

private theorem ec53995_4549_1_1118 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p) ec53995_4549_1_102 (ec53995_4549_1_974 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p)

private theorem ec53995_4549_1_1122 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p)

private theorem ec53995_4549_1_1126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p)

private theorem ec53995_4549_1_1130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) ec53995_4549_1_1096) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26190484) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26190484) ec53995_4549_1_1096

private theorem ec53995_4549_1_1133 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) ec53995_4549_1_1096), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 s ec53995_4549_1_1096 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26190484) ec53995_4549_1_1096

private theorem ec53995_4549_1_1135 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) ec53995_4549_1_1096) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26190484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26190484) ec53995_4549_1_1096

private theorem ec53995_4549_1_1144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_162 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_324 (ec53995_4549_1_946 p)

private theorem ec53995_4549_1_1146 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) ec53995_4549_1_1096) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 26190484) ec53995_4549_1_1096 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26190484) ec53995_4549_1_1096

private theorem ec53995_4549_1_1151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) ec53995_4549_1_1096) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26190484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26190484) ec53995_4549_1_1096

private theorem ec53995_4549_1_1154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_288 (ec53995_4549_1_946 p)

private theorem ec53995_4549_1_1161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) ec53995_4549_1_162 (ec53995_4549_1_946 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_319 (ec53995_4549_1_946 p)

private theorem ec53995_4549_1_1162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_162 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_284 (ec53995_4549_1_946 p)

private theorem ec53995_4549_1_1165 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1143 p)

private theorem ec53995_4549_1_1167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1143 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1143 p)

private theorem ec53995_4549_1_1238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_635 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_637 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53995_4549_1_635 p) (ec53995_4549_1_637 p) (ec53995_4549_1_235 p)

private theorem ec53995_4549_1_1242 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_326 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037

private theorem ec53995_4549_1_1249 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037

private theorem ec53995_4549_1_1261 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 ec53995_4549_1_326 ec53995_4549_1_1037 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037

private theorem ec53995_4549_1_1271 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_326 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037

private theorem ec53995_4549_1_1272 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1245

private theorem ec53995_4549_1_1273 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_1245

private theorem ec53995_4549_1_1274 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1245

private theorem ec53995_4549_1_1275 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1245

private theorem ec53995_4549_1_1280 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_1245

private theorem ec53995_4549_1_1282 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120

private theorem ec53995_4549_1_1283 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 ec53995_4549_1_163 ec53995_4549_1_1114 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114

private theorem ec53995_4549_1_1287 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120

private theorem ec53995_4549_1_1299 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 ec53995_4549_1_171 ec53995_4549_1_1120 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120

private theorem ec53995_4549_1_1305 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120

private theorem ec53995_4549_1_1306 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114

private theorem ec53995_4549_1_1307 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114

private theorem ec53995_4549_1_1311 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114

private theorem ec53995_4549_1_1315 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1313 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1313 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1313

private theorem ec53995_4549_1_1317 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1291

private theorem ec53995_4549_1_1318 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1313 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1313 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_1313

private theorem ec53995_4549_1_1319 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1313 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1313 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1313

private theorem ec53995_4549_1_1320 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1291 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1291 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1291

private theorem ec53995_4549_1_1322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1166 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_263 (ec53995_4549_1_1166 p)

private theorem ec53995_4549_1_1325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1166 p) ec53995_4549_1_175 (ec53995_4549_1_1166 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_250 (ec53995_4549_1_1166 p)

private theorem ec53995_4549_1_1330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1166 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_277 (ec53995_4549_1_1166 p)

private theorem ec53995_4549_1_1331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1166 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_308 (ec53995_4549_1_1166 p)

private theorem ec53995_4549_1_1345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1321 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1321 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1321 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1321 p)

private theorem ec53995_4549_1_1347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1321 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_1321 p)

private theorem ec53995_4549_1_1365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_91 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p)

private theorem ec53995_4549_1_1369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p) ec53995_4549_1_91 (ec53995_4549_1_1262 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p)

private theorem ec53995_4549_1_1374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_91 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p)

private theorem ec53995_4549_1_1376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1367 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1367 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1367 p)

private theorem ec53995_4549_1_1385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) ec53995_4549_1_180 (ec53995_4549_1_1234 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)

private theorem ec53995_4549_1_1387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_180 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)

private theorem ec53995_4549_1_1398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)

private theorem ec53995_4549_1_1402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_180 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p)

private theorem ec53995_4549_1_1405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1394 p)

private theorem ec53995_4549_1_1407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1394 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1394 p)

private theorem ec53995_4549_1_1410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1394 p)

private theorem ec53995_4549_1_1431 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572 ec53995_4549_1_27 ec53995_4549_1_327 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572 ec53995_4549_1_27 ec53995_4549_1_64 ec53995_4549_1_327 ec53995_4549_1_680

private theorem ec53995_4549_1_1434 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577 ec53995_4549_1_15 ec53995_4549_1_330 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577 ec53995_4549_1_15 ec53995_4549_1_67 ec53995_4549_1_330 ec53995_4549_1_699

private theorem ec53995_4549_1_1492 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_146) ec53995_4549_1_422 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4549_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4549_1_146)) (Nat.mul n ec53995_4549_1_422) :=
  ec53995_4549_1_1272 ec53995_4549_1_146 ec53995_4549_1_422

private theorem ec53995_4549_1_1500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_711 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_757 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53995_4549_1_711 p) (ec53995_4549_1_757 p) (ec53995_4549_1_559 p)

private theorem ec53995_4549_1_1561 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_51 ec53995_4549_1_377 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781

private theorem ec53995_4549_1_1584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1535 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1535 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_308 (ec53995_4549_1_1535 p)

private theorem ec53995_4549_1_1585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1535 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1535 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_277 (ec53995_4549_1_1535 p)

private theorem ec53995_4549_1_1587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1535 p) ec53995_4549_1_175 (ec53995_4549_1_1535 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_250 (ec53995_4549_1_1535 p)

private theorem ec53995_4549_1_1589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1535 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1535 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_263 (ec53995_4549_1_1535 p)

private theorem ec53995_4549_1_1598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1591 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_1591 p)

private theorem ec53995_4549_1_1600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1591 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1591 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1591 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1591 p)

private theorem ec53995_4549_1_1646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) ec53995_4549_1_164 (ec53995_4549_1_1582 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)

private theorem ec53995_4549_1_1650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 705336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 705336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 705336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_164 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)

private theorem ec53995_4549_1_1651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 705336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 705336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 705336) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)

private theorem ec53995_4549_1_1653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 705336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 705336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 705336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_164 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p)

private theorem ec53995_4549_1_1655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1645 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1645 p)

private theorem ec53995_4549_1_1657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1645 p)

private theorem ec53995_4549_1_1659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1645 p)

private theorem ec53995_4549_1_1677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), (@LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_1416 p C f) → False) → @LT.lt Real Real.instLT (ec53995_4549_1_1416 p C f) (ec53995_4549_1_838 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_861 p (ec53995_4549_1_1416 p C f)

private theorem ec53995_4549_1_1679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1610 p) ec53995_4549_1_175 (ec53995_4549_1_1610 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_250 (ec53995_4549_1_1610 p)

private theorem ec53995_4549_1_1681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1610 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_263 (ec53995_4549_1_1610 p)

private theorem ec53995_4549_1_1682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1610 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_308 (ec53995_4549_1_1610 p)

private theorem ec53995_4549_1_1687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_277 (ec53995_4549_1_1610 p)

private theorem ec53995_4549_1_1688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1685 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_1685 p)

private theorem ec53995_4549_1_1693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1685 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1685 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1685 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1685 p)

private theorem ec53995_4549_1_1697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762 ec53995_4549_1_117 ec53995_4549_1_573 :=
  ec53995_4549_1_914 ec53995_4549_1_117 ec53995_4549_1_66 ec53995_4549_1_573 ec53995_4549_1_916

private theorem ec53995_4549_1_1727 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 ec53995_4549_1_73 ec53995_4549_1_609 :=
  ec53995_4549_1_954 ec53995_4549_1_73 ec53995_4549_1_64 ec53995_4549_1_609 ec53995_4549_1_948

private theorem ec53995_4549_1_1733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_913 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_993 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53995_4549_1_913 p) (ec53995_4549_1_993 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53995_4549_1_76 (ec53995_4549_1_662 p))

private theorem ec53995_4549_1_1751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) ec53995_4549_1_262 (ec53995_4549_1_1691 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)

private theorem ec53995_4549_1_1752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3687960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3687960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3687960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_262 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)

private theorem ec53995_4549_1_1755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3687960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3687960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3687960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_262 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)

private theorem ec53995_4549_1_1757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3687960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3687960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3687960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)

private theorem ec53995_4549_1_1759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_1756 p)

private theorem ec53995_4549_1_1777 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867 ec53995_4549_1_38 ec53995_4549_1_712 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867 ec53995_4549_1_38 ec53995_4549_1_64 ec53995_4549_1_712 ec53995_4549_1_998

private theorem ec53995_4549_1_1779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p) ec53995_4549_1_2 (ec53995_4549_1_704 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p) ec53995_4549_1_2 (ec53995_4549_1_90 p) (ec53995_4549_1_704 p) (ec53995_4549_1_1000 p)

private theorem ec53995_4549_1_1799 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907 ec53995_4549_1_52 ec53995_4549_1_386 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907 ec53995_4549_1_52 ec53995_4549_1_620 ec53995_4549_1_386 ec53995_4549_1_1033

private theorem ec53995_4549_1_1800 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 ec53995_4549_1_60 ec53995_4549_1_398 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 ec53995_4549_1_60 ec53995_4549_1_620 ec53995_4549_1_398 ec53995_4549_1_1036

private theorem ec53995_4549_1_1816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) ec53995_4549_1_80 (ec53995_4549_1_658 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1077 p ec53995_4549_1_80 (ec53995_4549_1_169 p) (ec53995_4549_1_658 p) (ec53995_4549_1_1074 p)

private theorem ec53995_4549_1_1818 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 ec53995_4549_1_80 ec53995_4549_1_710 :=
  ec53995_4549_1_1079 ec53995_4549_1_80 ec53995_4549_1_66 ec53995_4549_1_710 ec53995_4549_1_1065

private theorem ec53995_4549_1_1848 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p) ec53995_4549_1_21 (ec53995_4549_1_745 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p) ec53995_4549_1_21 (ec53995_4549_1_169 p) (ec53995_4549_1_745 p) (ec53995_4549_1_1118 p)

private theorem ec53995_4549_1_1855 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) ec53995_4549_1_80 ec53995_4549_1_710 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1154 p ec53995_4549_1_80 (ec53995_4549_1_208 p) ec53995_4549_1_710 (ec53995_4549_1_1161 p)

private theorem ec53995_4549_1_1906 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 ec53995_4549_1_197 ec53995_4549_1_795 :=
  ec53995_4549_1_1249 ec53995_4549_1_197 ec53995_4549_1_66 ec53995_4549_1_795 ec53995_4549_1_1261

private theorem ec53995_4549_1_1931 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762 ec53995_4549_1_50 ec53995_4549_1_310 :=
  ec53995_4549_1_914 ec53995_4549_1_50 ec53995_4549_1_67 ec53995_4549_1_310 ec53995_4549_1_1697

private theorem ec53995_4549_1_1939 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 ec53995_4549_1_97 ec53995_4549_1_904 :=
  ec53995_4549_1_1282 ec53995_4549_1_97 ec53995_4549_1_64 ec53995_4549_1_904 ec53995_4549_1_1299

private theorem ec53995_4549_1_1941 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 ec53995_4549_1_94 ec53995_4549_1_886 :=
  ec53995_4549_1_1306 ec53995_4549_1_94 ec53995_4549_1_67 ec53995_4549_1_886 ec53995_4549_1_1283

private theorem ec53995_4549_1_1953 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1166 p) ec53995_4549_1_93 (ec53995_4549_1_628 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1322 p ec53995_4549_1_93 (ec53995_4549_1_633 p) (ec53995_4549_1_628 p) (ec53995_4549_1_1325 p)

private theorem ec53995_4549_1_1955 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 ec53995_4549_1_31 ec53995_4549_1_404 :=
  ec53995_4549_1_954 ec53995_4549_1_31 ec53995_4549_1_68 ec53995_4549_1_404 ec53995_4549_1_1727

private theorem ec53995_4549_1_1978 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p) ec53995_4549_1_54 ec53995_4549_1_357 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p) ec53995_4549_1_54 (ec53995_4549_1_937 p) ec53995_4549_1_357 (ec53995_4549_1_1369 p)

private theorem ec53995_4549_1_1979 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) ec53995_4549_1_74 (ec53995_4549_1_955 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1398 p ec53995_4549_1_74 (ec53995_4549_1_169 p) (ec53995_4549_1_955 p) (ec53995_4549_1_1385 p)

private theorem ec53995_4549_1_2007 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_882 p) ec53995_4549_1_0 ec53995_4549_1_358 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1077 p ec53995_4549_1_0 (ec53995_4549_1_208 p) ec53995_4549_1_358 (ec53995_4549_1_1816 p)

private theorem ec53995_4549_1_2014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 ec53995_4549_1_899 ec53995_4549_1_0 ec53995_4549_1_358 :=
  ec53995_4549_1_1079 ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 ec53995_4549_1_1818

private theorem ec53995_4549_1_2045 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4549_1_162 (ec53995_4549_1_946 p) ec53995_4549_1_0 ec53995_4549_1_358 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1154 p ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 (ec53995_4549_1_1855 p)

private theorem ec53995_4549_1_2082 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 ec53995_4549_1_82 ec53995_4549_1_610 :=
  ec53995_4549_1_1249 ec53995_4549_1_82 ec53995_4549_1_67 ec53995_4549_1_610 ec53995_4549_1_1906

private theorem ec53995_4549_1_2090 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1166 p) ec53995_4549_1_15 (ec53995_4549_1_431 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1322 p ec53995_4549_1_15 ec53995_4549_1_65 (ec53995_4549_1_431 p) (ec53995_4549_1_1953 p)

private theorem ec53995_4549_1_2102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p)) ec53995_4549_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_91 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1365 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec53995_4549_1_1978 p)

private theorem ec53995_4549_1_2106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 ec53995_4549_1_45 ec53995_4549_1_420 :=
  ec53995_4549_1_1282 ec53995_4549_1_45 ec53995_4549_1_620 ec53995_4549_1_420 ec53995_4549_1_1939

private theorem ec53995_4549_1_2107 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 ec53995_4549_1_26 ec53995_4549_1_393 :=
  ec53995_4549_1_1306 ec53995_4549_1_26 ec53995_4549_1_620 ec53995_4549_1_393 ec53995_4549_1_1941

private theorem ec53995_4549_1_2112 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1535 p) ec53995_4549_1_93 (ec53995_4549_1_1432 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1589 p ec53995_4549_1_93 (ec53995_4549_1_169 p) (ec53995_4549_1_1432 p) (ec53995_4549_1_1587 p)

private theorem ec53995_4549_1_2134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) ec53995_4549_1_17 ec53995_4549_1_395 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1398 p ec53995_4549_1_17 (ec53995_4549_1_667 p) ec53995_4549_1_395 (ec53995_4549_1_1979 p)

private theorem ec53995_4549_1_2136 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) ec53995_4549_1_84 (ec53995_4549_1_1296 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1651 p ec53995_4549_1_84 (ec53995_4549_1_667 p) (ec53995_4549_1_1296 p) (ec53995_4549_1_1646 p)

private theorem ec53995_4549_1_2144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1610 p) ec53995_4549_1_93 (ec53995_4549_1_1544 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1681 p ec53995_4549_1_93 ec53995_4549_1_67 (ec53995_4549_1_1544 p) (ec53995_4549_1_1679 p)

private theorem ec53995_4549_1_2153 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 ec53995_4549_1_16 ec53995_4549_1_353 :=
  ec53995_4549_1_1249 ec53995_4549_1_16 ec53995_4549_1_68 ec53995_4549_1_353 ec53995_4549_1_2082

private theorem ec53995_4549_1_2160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) ec53995_4549_1_193 ec53995_4549_1_1206 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1757 p ec53995_4549_1_193 (ec53995_4549_1_965 p) ec53995_4549_1_1206 (ec53995_4549_1_1751 p)

private theorem ec53995_4549_1_2199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_326 (nat_lit 1)) :=
  ec53995_4549_1_1242 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_4549_1_2153

private theorem ec53995_4549_1_2214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1535 p) ec53995_4549_1_15 (ec53995_4549_1_932 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1589 p ec53995_4549_1_15 (ec53995_4549_1_633 p) (ec53995_4549_1_932 p) (ec53995_4549_1_2112 p)

private theorem ec53995_4549_1_2233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) ec53995_4549_1_49 ec53995_4549_1_366 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1651 p ec53995_4549_1_49 (ec53995_4549_1_965 p) ec53995_4549_1_366 (ec53995_4549_1_2136 p)

private theorem ec53995_4549_1_2268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1610 p) ec53995_4549_1_15 (ec53995_4549_1_1119 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1681 p ec53995_4549_1_15 (ec53995_4549_1_737 p) (ec53995_4549_1_1119 p) (ec53995_4549_1_2144 p)

private theorem ec53995_4549_1_2271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) ec53995_4549_1_72 ec53995_4549_1_675 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1757 p ec53995_4549_1_72 ec53995_4549_1_620 ec53995_4549_1_675 (ec53995_4549_1_2160 p)

private theorem ec53995_4549_1_2364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) ec53995_4549_1_30 ec53995_4549_1_390 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1757 p ec53995_4549_1_30 ec53995_4549_1_222 ec53995_4549_1_390 (ec53995_4549_1_2271 p)

private theorem ec53995_4549_1_2394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p)) ec53995_4549_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_262 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1752 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3687960)) (ec53995_4549_1_2364 p)

private theorem ec53995_4549_1_2398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_757 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_809 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53995_4549_1_757 p) (ec53995_4549_1_809 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53995_4549_1_112 p) (ec53995_4549_1_549 p) (ec53995_4549_1_611 p) (ec53995_4549_1_757 p) (ec53995_4549_1_809 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_4549_1_436 p (ec53995_4549_1_549 p)) (ec53995_4549_1_757 p) (ec53995_4549_1_1001 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4549_1_112 p) (ec53995_4549_1_549 p) (ec53995_4549_1_578 p) (ec53995_4549_1_766 p) (ec53995_4549_1_1001 p) (ec53995_4549_1_133 p) (ec53995_4549_1_574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53995_4549_1_112 p) ec53995_4549_1_146 (ec53995_4549_1_766 p) (ec53995_4549_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53995_4549_1_766 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4549_1_549 p) (ec53995_4549_1_112 p) (ec53995_4549_1_766 p) (ec53995_4549_1_578 p) (ec53995_4549_1_1001 p) (ec53995_4549_1_574 p) (ec53995_4549_1_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53995_4549_1_112 p) (ec53995_4549_1_766 p) ec53995_4549_1_146 (ec53995_4549_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53995_4549_1_766 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4549_1_809 p)) (ec53995_4549_1_246 p))

private theorem ec53995_4549_1_2411 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (Nat.add ec53995_4549_1_428 ec53995_4549_1_587) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 (nat_lit 0) (ec53995_4549_1_129 ec53995_4549_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4549_1_787) (ec53995_4549_1_788 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_787 ec53995_4549_1_428 ec53995_4549_1_587 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_787 ec53995_4549_1_311 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_787 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4549_1_787) (ec53995_4549_1_798 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4549_1_1561) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_4549_1_146) ec53995_4549_1_214 ec53995_4549_1_300 ec53995_4549_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_787 ec53995_4549_1_146 ec53995_4549_1_207 (nat_lit 1000000) (ec53995_4549_1_788 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4549_1_1561)) (ec53995_4549_1_798 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_4549_1_214 ec53995_4549_1_146 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_4549_1_128)))

private theorem ec53995_4549_1_2418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4549_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_100 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_4549_1_214 (ec53995_4549_1_100 p) (ec53995_4549_1_343 p) ec53995_4549_1_2411

private theorem ec53995_4549_1_2419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_100 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 (ec53995_4549_1_100 p) ec53995_4549_1_2411 (ec53995_4549_1_343 p)

private theorem ec53995_4549_1_2423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_100 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4549_1_100 p) (ec53995_4549_1_112 p) (ec53995_4549_1_225 p) (ec53995_4549_1_2419 p)

private theorem ec53995_4549_1_2424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_112 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_100 p) (ec53995_4549_1_112 p) (ec53995_4549_1_2419 p) (ec53995_4549_1_225 p)

private theorem ec53995_4549_1_2431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_630 p) ec53995_4549_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_812 p).1 ((ec53995_4549_1_534 p).1 (ec53995_4549_1_2424 p))

private theorem ec53995_4549_1_2468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_635 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_637 p) (ec53995_4549_1_635 p) ((ec53995_4549_1_532 p).1 (ec53995_4549_1_2424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_635 p) (ec53995_4549_1_637 p) (ec53995_4549_1_235 p))

private theorem ec53995_4549_1_2475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_90 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_635 p) (ec53995_4549_1_90 p) (ec53995_4549_1_2468 p) (ec53995_4549_1_707 p)

private theorem ec53995_4549_1_2476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_635 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4549_1_635 p) (ec53995_4549_1_90 p) (ec53995_4549_1_707 p) (ec53995_4549_1_2468 p)

private theorem ec53995_4549_1_2479 :
    @LT.lt Real Real.instLT ec53995_4549_1_643 ec53995_4549_1_242 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53995_4549_1_111 ec53995_4549_1_905 (Nat.add ec53995_4549_1_399 ec53995_4549_1_278) ec53995_4549_1_643 ec53995_4549_1_242 (Nat.mul (nat_lit 10) ec53995_4549_1_303) (Nat.mul (nat_lit 7) ec53995_4549_1_194) (ec53995_4549_1_1050 ec53995_4549_1_620 ec53995_4549_1_303 (nat_lit 10) (ec53995_4549_1_1030 ec53995_4549_1_60 ec53995_4549_1_620 ec53995_4549_1_398 ec53995_4549_1_1036)) (ec53995_4549_1_1052 ec53995_4549_1_146 ec53995_4549_1_194 (nat_lit 7) (ec53995_4549_1_1029 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_4549_1_1800)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1038 ec53995_4549_1_654 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53995_4549_1_146) ec53995_4549_1_399 ec53995_4549_1_278 (ec53995_4549_1_1052 ec53995_4549_1_620 ec53995_4549_1_333 (nat_lit 100) (ec53995_4549_1_1029 ec53995_4549_1_60 ec53995_4549_1_620 ec53995_4549_1_398 ec53995_4549_1_1036)) (ec53995_4549_1_1050 ec53995_4549_1_146 ec53995_4549_1_201 (nat_lit 70) (ec53995_4549_1_1030 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_4549_1_1800)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec53995_4549_1_2482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26190484) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1130 (ec53995_4549_1_2473 p C f)

private theorem ec53995_4549_1_2483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26190484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1151 (ec53995_4549_1_2473 p C f)

private theorem ec53995_4549_1_2485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26190484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26190484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26190484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1135 (ec53995_4549_1_2473 p C f)

private theorem ec53995_4549_1_2486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1133 (ec53995_4549_1_2473 p C f)

private theorem ec53995_4549_1_2492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2484 p C f)

private theorem ec53995_4549_1_2510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_611 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53995_4549_1_611 p) (ec53995_4549_1_90 p) Bool.false (nat_lit 4) (nat_lit 1) (ec53995_4549_1_661 p) ((by decide +kernel))).1 (ec53995_4549_1_2475 p)

private theorem ec53995_4549_1_2514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_620 ec53995_4549_1_1263 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4549_1_620) (Nat.mul n ec53995_4549_1_1263) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2502 p C f ec53995_4549_1_620 ec53995_4549_1_1263

private theorem ec53995_4549_1_2519 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_620 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec53995_4549_1_88 ec53995_4549_1_907 (Nat.add ec53995_4549_1_434 ec53995_4549_1_622) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_620 (nat_lit 0) (ec53995_4549_1_140 ec53995_4549_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4549_1_1035) (ec53995_4549_1_1032 ec53995_4549_1_52 ec53995_4549_1_620 ec53995_4549_1_386 ec53995_4549_1_1033) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_1035 ec53995_4549_1_434 ec53995_4549_1_622 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_1035 ec53995_4549_1_251 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53995_4549_1_1035 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_192 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4549_1_1035) (ec53995_4549_1_1034 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53995_4549_1_1799) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1035 ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_269 ec53995_4549_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_1035 ec53995_4549_1_146 ec53995_4549_1_200 (nat_lit 69) (ec53995_4549_1_1032 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53995_4549_1_1799)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_1035 ec53995_4549_1_620 ec53995_4549_1_274 (nat_lit 100) (ec53995_4549_1_1034 ec53995_4549_1_52 ec53995_4549_1_620 ec53995_4549_1_386 ec53995_4549_1_1033)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec53995_4549_1_2526 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_67 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_620 ec53995_4549_1_67 ec53995_4549_1_2519 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53995_4549_1_67 ec53995_4549_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec53995_4549_1_2555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)

private theorem ec53995_4549_1_2557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)

private theorem ec53995_4549_1_2561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)

private theorem ec53995_4549_1_2564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17621302746702834852128358400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17621302746702834852128358400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17621302746702834852128358400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)

private theorem ec53995_4549_1_2566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2573 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2559 p η C f)

private theorem ec53995_4549_1_2580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_750 p).1 (ec53995_4549_1_2475 p) ((ec53995_4549_1_533 p).1 (ec53995_4549_1_2424 p))

private theorem ec53995_4549_1_2581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_750 p).2.2.2.2.2.2.2.2.2.2.1 (ec53995_4549_1_2580 p)

private theorem ec53995_4549_1_2589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_611 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec53995_4549_1_99 (ec53995_4549_1_864 p) (Nat.add ec53995_4549_1_493 ec53995_4549_1_603) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_611 p) (nat_lit 0) (ec53995_4549_1_124 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4549_1_995 p)) (ec53995_4549_1_997 p (nat_lit 1) (ec53995_4549_1_611 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53995_4549_1_1779 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_995 p) ec53995_4549_1_493 ec53995_4549_1_603 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_995 p) ec53995_4549_1_415 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_995 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_90 p) (nat_lit 0) ec53995_4549_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_995 p)) (ec53995_4549_1_999 p ec53995_4549_1_2 (ec53995_4549_1_90 p) (ec53995_4549_1_704 p) (ec53995_4549_1_1000 p)) (ec53995_4549_1_2475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_995 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53995_4549_1_90 p)) (ec53995_4549_1_611 p) ec53995_4549_1_421 ec53995_4549_1_161 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_995 p) (ec53995_4549_1_90 p) ec53995_4549_1_287 (nat_lit 4) (ec53995_4549_1_997 p ec53995_4549_1_2 (ec53995_4549_1_90 p) (ec53995_4549_1_704 p) (ec53995_4549_1_1000 p))) (ec53995_4549_1_999 p (nat_lit 1) (ec53995_4549_1_611 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53995_4549_1_1779 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53995_4549_1_611 p) (ec53995_4549_1_90 p) Bool.false (nat_lit 4) (nat_lit 0) (ec53995_4549_1_661 p))))

private theorem ec53995_4549_1_2592 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_1586 p C f) (ec53995_4549_1_877 p) → ec53995_4549_1_845 p (ec53995_4549_1_1416 p C f) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec53995_4549_1_845 p (ec53995_4549_1_1416 p C f)) (ec53995_4549_1_877 p) (ec53995_4549_1_1586 p C f) (ec53995_4549_1_950 p (ec53995_4549_1_1393 p C f) (ec53995_4549_1_2580 p))

private theorem ec53995_4549_1_2602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_112 p) (ec53995_4549_1_611 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_611 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_718 p).2.2.2.2.2.2.2.2.2.2.1 ((ec53995_4549_1_718 p).1 (ec53995_4549_1_2424 p) (ec53995_4549_1_2589 p))

private theorem ec53995_4549_1_2605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_1045 (ec53995_4549_1_2466 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_1045 (ec53995_4549_1_169 p) (ec53995_4549_1_2466 p C f) (ec53995_4549_1_2486 p C f)

private theorem ec53995_4549_1_2608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_169 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_1045) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_1045 (ec53995_4549_1_169 p) (ec53995_4549_1_2466 p C f) (ec53995_4549_1_2486 p C f)

private theorem ec53995_4549_1_2610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_993 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_711 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53995_4549_1_993 p) (ec53995_4549_1_711 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53995_4549_1_226 (ec53995_4549_1_711 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4549_1_76)) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_757 p) (ec53995_4549_1_711 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4549_1_549 p) (ec53995_4549_1_112 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_611 p) (ec53995_4549_1_549 p) (ec53995_4549_1_2589 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_549 p) (ec53995_4549_1_611 p) (ec53995_4549_1_246 p))) (ec53995_4549_1_2424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_711 p) (ec53995_4549_1_757 p) (ec53995_4549_1_559 p)))

private theorem ec53995_4549_1_2626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_1021 (ec53995_4549_1_2430 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_1021 (ec53995_4549_1_600 p C f) (ec53995_4549_1_2430 p C f) (ec53995_4549_1_2605 p C f)

private theorem ec53995_4549_1_2634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_887 (ec53995_4549_1_2552 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_887 (ec53995_4549_1_638 p) (ec53995_4549_1_2552 p η C f) (ec53995_4549_1_2561 p η C f)

private theorem ec53995_4549_1_2651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_971 (ec53995_4549_1_2415 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_971 (ec53995_4549_1_667 p) (ec53995_4549_1_2415 p C f) (ec53995_4549_1_2626 p C f)

private theorem ec53995_4549_1_2656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_169 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_338 (ec53995_4549_1_208 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_66 ec53995_4549_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 32) ec53995_4549_1_176 ec53995_4549_1_762 (Nat.add ec53995_4549_1_537 ec53995_4549_1_1128) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_66 (nat_lit 0) (ec53995_4549_1_241 ec53995_4549_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4549_1_915) (ec53995_4549_1_920 ec53995_4549_1_117 ec53995_4549_1_66 ec53995_4549_1_573 ec53995_4549_1_916) (nat_lit 0) ((by decide +kernel)) (ec53995_4549_1_924 ec53995_4549_1_537 ec53995_4549_1_1128 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_915 ec53995_4549_1_457 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_915 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_67 (nat_lit 0) ec53995_4549_1_411 ec53995_4549_1_933 (ec53995_4549_1_917 ec53995_4549_1_50 ec53995_4549_1_67 ec53995_4549_1_310 ec53995_4549_1_1697) ec53995_4549_1_2526)) (ec53995_4549_1_924 ec53995_4549_1_423 ec53995_4549_1_911 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53995_4549_1_915 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_68 (nat_lit 0) ec53995_4549_1_282 ec53995_4549_1_933 (ec53995_4549_1_917 (nat_lit 1) ec53995_4549_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) ec53995_4549_1_1931) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 28) ec53995_4549_1_78 ec53995_4549_1_572 (Nat.add ec53995_4549_1_496 ec53995_4549_1_595) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_68 (nat_lit 0) (ec53995_4549_1_142 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4549_1_689) (ec53995_4549_1_683 (nat_lit 1) ec53995_4549_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec53995_4549_1_1431) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_689 ec53995_4549_1_496 ec53995_4549_1_595 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_689 ec53995_4549_1_416 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_689 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_64 (nat_lit 0) ec53995_4549_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4549_1_689) (ec53995_4549_1_705 ec53995_4549_1_27 ec53995_4549_1_64 ec53995_4549_1_327 ec53995_4549_1_680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec53995_4549_1_87 ec53995_4549_1_867 (Nat.add ec53995_4549_1_427 ec53995_4549_1_629) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_64 (nat_lit 0) (ec53995_4549_1_149 ec53995_4549_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4549_1_996) (ec53995_4549_1_994 ec53995_4549_1_38 ec53995_4549_1_64 ec53995_4549_1_712 ec53995_4549_1_998) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_996 ec53995_4549_1_427 ec53995_4549_1_629 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_996 ec53995_4549_1_329 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_996 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_620 (nat_lit 0) ec53995_4549_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4549_1_996) (ec53995_4549_1_1003 (nat_lit 1) ec53995_4549_1_620 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec53995_4549_1_1777) ec53995_4549_1_2519)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53995_4549_1_996 ec53995_4549_1_647 ec53995_4549_1_139 ec53995_4549_1_253 ec53995_4549_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_996 ec53995_4549_1_620 ec53995_4549_1_191 (nat_lit 594) (ec53995_4549_1_994 (nat_lit 1) ec53995_4549_1_620 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec53995_4549_1_1777)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4549_1_996 ec53995_4549_1_64 ec53995_4549_1_255 (nat_lit 256) (ec53995_4549_1_1003 ec53995_4549_1_38 ec53995_4549_1_64 ec53995_4549_1_712 ec53995_4549_1_998)) ec53995_4549_1_442))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_689 ec53995_4549_1_137 ec53995_4549_1_68 ec53995_4549_1_362 ec53995_4549_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_689 ec53995_4549_1_64 ec53995_4549_1_275 (nat_lit 6) (ec53995_4549_1_683 ec53995_4549_1_27 ec53995_4549_1_64 ec53995_4549_1_327 ec53995_4549_1_680)) (ec53995_4549_1_705 (nat_lit 1) ec53995_4549_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) ec53995_4549_1_1431) ec53995_4549_1_218))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_915 ec53995_4549_1_346 ec53995_4549_1_66 ec53995_4549_1_646 ec53995_4549_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53995_4549_1_915 ec53995_4549_1_138 ec53995_4549_1_68 ec53995_4549_1_478 ec53995_4549_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_915 ec53995_4549_1_67 ec53995_4549_1_401 (nat_lit 6) (ec53995_4549_1_920 ec53995_4549_1_50 ec53995_4549_1_67 ec53995_4549_1_310 ec53995_4549_1_1697)) (ec53995_4549_1_920 (nat_lit 1) ec53995_4549_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) ec53995_4549_1_1931)) (ec53995_4549_1_917 ec53995_4549_1_117 ec53995_4549_1_66 ec53995_4549_1_573 ec53995_4549_1_916) ec53995_4549_1_437)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53995_4549_1_338 ec53995_4549_1_66 ec53995_4549_1_590)) (ec53995_4549_1_2418 p)) (ec53995_4549_1_2423 p)

private theorem ec53995_4549_1_2669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_927 (ec53995_4549_1_2403 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_927 (ec53995_4549_1_208 p) (ec53995_4549_1_2403 p C f) (ec53995_4549_1_2651 p C f)

private theorem ec53995_4549_1_2674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_854 (ec53995_4549_1_2545 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_854 (ec53995_4549_1_2096 p η C f) (ec53995_4549_1_2545 p η C f) (ec53995_4549_1_2634 p η C f)

private theorem ec53995_4549_1_2688 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1245 (Nat.add ec53995_4549_1_839 ec53995_4549_1_1570) (Bool.or Bool.true Bool.true) :=
  ec53995_4549_1_1280 ec53995_4549_1_839 ec53995_4549_1_1570 Bool.true Bool.true (ec53995_4549_1_1273 ec53995_4549_1_785 Bool.true (nat_lit 38399) (ec53995_4549_1_1274 ec53995_4549_1_217 ec53995_4549_1_141 ec53995_4549_1_448 ec53995_4549_1_551 (ec53995_4549_1_1492 (nat_lit 69) ec53995_4549_1_2199) (ec53995_4549_1_1275 ec53995_4549_1_67 ec53995_4549_1_526 (nat_lit 100) (ec53995_4549_1_1271 ec53995_4549_1_82 ec53995_4549_1_67 ec53995_4549_1_610 ec53995_4549_1_1906)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53995_4549_1_163 ec53995_4549_1_1114 (Nat.add ec53995_4549_1_692 ec53995_4549_1_740) ec53995_4549_1_217 ec53995_4549_1_141 (Nat.mul (nat_lit 69) ec53995_4549_1_294) (Nat.mul (nat_lit 100) ec53995_4549_1_463) (ec53995_4549_1_1320 ec53995_4549_1_146 ec53995_4549_1_294 (nat_lit 69) (ec53995_4549_1_1311 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_4549_1_2107)) (ec53995_4549_1_1317 ec53995_4549_1_67 ec53995_4549_1_463 (nat_lit 100) (ec53995_4549_1_1307 ec53995_4549_1_94 ec53995_4549_1_67 ec53995_4549_1_886 ec53995_4549_1_1283)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_1291 ec53995_4549_1_692 ec53995_4549_1_740 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1291 ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_402 ec53995_4549_1_447 (ec53995_4549_1_1317 ec53995_4549_1_146 ec53995_4549_1_328 (nat_lit 69) (ec53995_4549_1_1307 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_4549_1_2107)) (ec53995_4549_1_1320 ec53995_4549_1_620 ec53995_4549_1_403 (nat_lit 100) (ec53995_4549_1_1311 ec53995_4549_1_26 ec53995_4549_1_620 ec53995_4549_1_393 ec53995_4549_1_1941)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_1291 ec53995_4549_1_679 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_1291 ec53995_4549_1_620 ec53995_4549_1_67 ec53995_4549_1_425 ec53995_4549_1_444 (ec53995_4549_1_1307 ec53995_4549_1_26 ec53995_4549_1_620 ec53995_4549_1_393 ec53995_4549_1_1941) (ec53995_4549_1_1311 ec53995_4549_1_94 ec53995_4549_1_67 ec53995_4549_1_886 ec53995_4549_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53995_4549_1_1280 ec53995_4549_1_807 ec53995_4549_1_1203 Bool.true Bool.false (ec53995_4549_1_1273 ec53995_4549_1_759 Bool.true (nat_lit 99) (ec53995_4549_1_1274 ec53995_4549_1_244 ec53995_4549_1_145 ec53995_4549_1_450 ec53995_4549_1_523 (ec53995_4549_1_1492 (nat_lit 61479) ec53995_4549_1_2199) (ec53995_4549_1_1275 ec53995_4549_1_68 ec53995_4549_1_469 (nat_lit 6400) (ec53995_4549_1_1271 ec53995_4549_1_16 ec53995_4549_1_68 ec53995_4549_1_353 ec53995_4549_1_2082)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec53995_4549_1_186 ec53995_4549_1_797 (Nat.add ec53995_4549_1_770 ec53995_4549_1_763) ec53995_4549_1_244 ec53995_4549_1_145 (Nat.mul (nat_lit 61479) ec53995_4549_1_279) (Nat.mul (nat_lit 6400) ec53995_4549_1_354) (ec53995_4549_1_964 ec53995_4549_1_146 ec53995_4549_1_279 (nat_lit 61479) (ec53995_4549_1_960 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_4549_1_1955)) (ec53995_4549_1_972 ec53995_4549_1_68 ec53995_4549_1_354 (nat_lit 6400) (ec53995_4549_1_957 ec53995_4549_1_31 ec53995_4549_1_68 ec53995_4549_1_404 ec53995_4549_1_1727)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_945 ec53995_4549_1_770 ec53995_4549_1_763 Bool.true Bool.false (ec53995_4549_1_961 ec53995_4549_1_716 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_945 ec53995_4549_1_231 ec53995_4549_1_136 ec53995_4549_1_408 ec53995_4549_1_503 (ec53995_4549_1_972 ec53995_4549_1_146 ec53995_4549_1_254 (nat_lit 20493) (ec53995_4549_1_957 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_4549_1_1955)) (ec53995_4549_1_964 ec53995_4549_1_64 ec53995_4549_1_472 (nat_lit 12800) (ec53995_4549_1_960 ec53995_4549_1_73 ec53995_4549_1_64 ec53995_4549_1_609 ec53995_4549_1_948)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53995_4549_1_171 ec53995_4549_1_1120 (Nat.add ec53995_4549_1_738 ec53995_4549_1_801) ec53995_4549_1_231 ec53995_4549_1_136 (Nat.mul (nat_lit 20493) ec53995_4549_1_264) (Nat.mul (nat_lit 12800) ec53995_4549_1_489) (ec53995_4549_1_1315 ec53995_4549_1_146 ec53995_4549_1_264 (nat_lit 20493) (ec53995_4549_1_1305 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_4549_1_2106)) (ec53995_4549_1_1319 ec53995_4549_1_64 ec53995_4549_1_489 (nat_lit 12800) (ec53995_4549_1_1287 ec53995_4549_1_97 ec53995_4549_1_64 ec53995_4549_1_904 ec53995_4549_1_1299)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_1313 ec53995_4549_1_738 ec53995_4549_1_801 Bool.true Bool.false (ec53995_4549_1_1318 ec53995_4549_1_696 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1313 ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_375 ec53995_4549_1_476 (ec53995_4549_1_1319 ec53995_4549_1_146 ec53995_4549_1_276 (nat_lit 69) (ec53995_4549_1_1287 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_4549_1_2106)) (ec53995_4549_1_1315 ec53995_4549_1_620 ec53995_4549_1_418 (nat_lit 100) (ec53995_4549_1_1305 ec53995_4549_1_45 ec53995_4549_1_620 ec53995_4549_1_420 ec53995_4549_1_1939)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53995_4549_1_1318 ec53995_4549_1_749 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53995_4549_1_1313 ec53995_4549_1_647 ec53995_4549_1_139 ec53995_4549_1_458 ec53995_4549_1_507 (ec53995_4549_1_1319 ec53995_4549_1_620 ec53995_4549_1_356 (nat_lit 594) (ec53995_4549_1_1287 ec53995_4549_1_45 ec53995_4549_1_620 ec53995_4549_1_420 ec53995_4549_1_1939)) (ec53995_4549_1_1315 ec53995_4549_1_64 ec53995_4549_1_477 (nat_lit 256) (ec53995_4549_1_1305 ec53995_4549_1_97 ec53995_4549_1_64 ec53995_4549_1_904 ec53995_4549_1_1299)) ec53995_4549_1_442)))))) (ec53995_4549_1_961 ec53995_4549_1_729 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_945 ec53995_4549_1_137 ec53995_4549_1_68 ec53995_4549_1_516 ec53995_4549_1_376 (ec53995_4549_1_972 ec53995_4549_1_64 ec53995_4549_1_445 (nat_lit 6) (ec53995_4549_1_957 ec53995_4549_1_73 ec53995_4549_1_64 ec53995_4549_1_609 ec53995_4549_1_948)) (ec53995_4549_1_960 ec53995_4549_1_31 ec53995_4549_1_68 ec53995_4549_1_404 ec53995_4549_1_1727) ec53995_4549_1_218)))))) (ec53995_4549_1_1273 ec53995_4549_1_1132 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_1245 ec53995_4549_1_346 ec53995_4549_1_66 ec53995_4549_1_782 ec53995_4549_1_564 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53995_4549_1_1245 ec53995_4549_1_138 ec53995_4549_1_68 ec53995_4549_1_567 ec53995_4549_1_480 (ec53995_4549_1_1272 ec53995_4549_1_67 ec53995_4549_1_524 (nat_lit 6) (ec53995_4549_1_1242 ec53995_4549_1_82 ec53995_4549_1_67 ec53995_4549_1_610 ec53995_4549_1_1906)) (ec53995_4549_1_1242 ec53995_4549_1_16 ec53995_4549_1_68 ec53995_4549_1_353 ec53995_4549_1_2082)) (ec53995_4549_1_1271 ec53995_4549_1_197 ec53995_4549_1_66 ec53995_4549_1_795 ec53995_4549_1_1261) ec53995_4549_1_437)))

private theorem ec53995_4549_1_2717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_157 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_665 p) (ec53995_4549_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_671 p) (ec53995_4549_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2004) ec53995_4549_1_102 (ec53995_4549_1_974 p) (Nat.add ec53995_4549_1_495 ec53995_4549_1_601) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_671 p) (nat_lit 0) (ec53995_4549_1_131 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4549_1_1113 p)) (ec53995_4549_1_1126 p (nat_lit 1) (ec53995_4549_1_671 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2004)) (ec53995_4549_1_1848 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1113 p) ec53995_4549_1_495 ec53995_4549_1_601 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1113 p) ec53995_4549_1_349 Bool.true (nat_lit 499) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1113 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_169 p) (nat_lit 0) ec53995_4549_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_1113 p)) (ec53995_4549_1_1122 p ec53995_4549_1_21 (ec53995_4549_1_169 p) (ec53995_4549_1_745 p) (ec53995_4549_1_1118 p)) (ec53995_4549_1_2656 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_1113 p) (ec53995_4549_1_286 p) (ec53995_4549_1_671 p) ec53995_4549_1_373 ec53995_4549_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1113 p) (ec53995_4549_1_169 p) ec53995_4549_1_268 (nat_lit 500) (ec53995_4549_1_1126 p ec53995_4549_1_21 (ec53995_4549_1_169 p) (ec53995_4549_1_745 p) (ec53995_4549_1_1118 p))) (ec53995_4549_1_1122 p (nat_lit 1) (ec53995_4549_1_671 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2004)) (ec53995_4549_1_1848 p)) (ec53995_4549_1_543 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_665 p) (ec53995_4549_1_671 p) (ec53995_4549_1_1238 p))) (ec53995_4549_1_2476 p)

private theorem ec53995_4549_1_2723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_169 p) ec53995_4549_1_1616 → @LE.le Real Real.instLE (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1577 ec53995_4549_1_1616) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2504 p C f (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) ec53995_4549_1_1577 ec53995_4549_1_1616 (ec53995_4549_1_2483 p C f ec53995_4549_1_927 (ec53995_4549_1_208 p) (ec53995_4549_1_2403 p C f) (ec53995_4549_1_2651 p C f))

private theorem ec53995_4549_1_2743 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1321 p) (Nat.add (nat_lit 0) ec53995_4549_1_297) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1321 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_157 p) (nat_lit 0) ec53995_4549_1_297 (ec53995_4549_1_1347 p) (ec53995_4549_1_1331 p (nat_lit 1) (ec53995_4549_1_157 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4549_1_2090 p)) (ec53995_4549_1_2717 p)

private theorem ec53995_4549_1_2744 :
    @LT.lt Real Real.instLT ec53995_4549_1_236 ec53995_4549_1_148 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec53995_4549_1_326 ec53995_4549_1_1037 (Nat.add ec53995_4549_1_839 ec53995_4549_1_1570) ec53995_4549_1_236 ec53995_4549_1_148 (Nat.mul (nat_lit 3519) ec53995_4549_1_345) (Nat.mul (nat_lit 256) ec53995_4549_1_560) (ec53995_4549_1_1275 ec53995_4549_1_146 ec53995_4549_1_345 (nat_lit 3519) (ec53995_4549_1_1271 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_4549_1_2153)) (ec53995_4549_1_1272 ec53995_4549_1_66 ec53995_4549_1_560 (nat_lit 256) (ec53995_4549_1_1242 ec53995_4549_1_197 ec53995_4549_1_66 ec53995_4549_1_795 ec53995_4549_1_1261)) (nat_lit 2499) ((by decide +kernel)) ec53995_4549_1_2688

private theorem ec53995_4549_1_2748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1321 p) ec53995_4549_1_1155 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1321 p) (Nat.add ec53995_4549_1_424 ec53995_4549_1_1155) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1345 p ec53995_4549_1_424 ec53995_4549_1_1155 Bool.true Bool.false (ec53995_4549_1_2743 p)

private theorem ec53995_4549_1_2757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_965 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_897) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_897 (ec53995_4549_1_965 p) (ec53995_4549_1_2396 p C f) (ec53995_4549_1_2669 p C f)

private theorem ec53995_4549_1_2759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_897 (ec53995_4549_1_2396 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_897 (ec53995_4549_1_965 p) (ec53995_4549_1_2396 p C f) (ec53995_4549_1_2669 p C f)

private theorem ec53995_4549_1_2760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_965 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_897) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_897 (ec53995_4549_1_965 p) (ec53995_4549_1_2396 p C f) (ec53995_4549_1_2669 p C f)

private theorem ec53995_4549_1_2778 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1069 (Nat.add ec53995_4549_1_347 ec53995_4549_1_519) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_1069 ec53995_4549_1_236 ec53995_4549_1_148 ec53995_4549_1_347 ec53995_4549_1_519 (ec53995_4549_1_1086 ec53995_4549_1_146 ec53995_4549_1_293 (nat_lit 3519) (ec53995_4549_1_1073 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_4549_1_2014)) (ec53995_4549_1_1094 ec53995_4549_1_66 ec53995_4549_1_459 (nat_lit 256) (ec53995_4549_1_1064 ec53995_4549_1_80 ec53995_4549_1_66 ec53995_4549_1_710 ec53995_4549_1_1065)) ec53995_4549_1_2744

private theorem ec53995_4549_1_2786 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1069 ec53995_4549_1_741 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1069 (Nat.add ec53995_4549_1_721 ec53995_4549_1_741) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_1069 ec53995_4549_1_721 ec53995_4549_1_741 Bool.true Bool.false ec53995_4549_1_2778

private theorem ec53995_4549_1_2814 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4549_1_1069 (Nat.add ec53995_4549_1_721 ec53995_4549_1_741) (Bool.or Bool.true Bool.false) :=
  ec53995_4549_1_2786 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_1069 ec53995_4549_1_702 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_1069 ec53995_4549_1_66 ec53995_4549_1_338 ec53995_4549_1_455 ec53995_4549_1_381 (ec53995_4549_1_1073 ec53995_4549_1_80 ec53995_4549_1_66 ec53995_4549_1_710 ec53995_4549_1_1065) (ec53995_4549_1_1064 ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 ec53995_4549_1_1818) ec53995_4549_1_590))

private theorem ec53995_4549_1_2835 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_709 p) ec53995_4549_1_1604 → @Eq Real (ec53995_4549_1_965 p) (ec53995_4549_1_709 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1567 ec53995_4549_1_1604) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2499 p C f (ec53995_4549_1_965 p) (ec53995_4549_1_709 p) ec53995_4549_1_1567 ec53995_4549_1_1604 (ec53995_4549_1_2760 p C f)

private theorem ec53995_4549_1_2848 :
    @LT.lt Real Real.instLT ec53995_4549_1_236 ec53995_4549_1_433 :=
  ec53995_4549_1_301 ec53995_4549_1_899 (Nat.add ec53995_4549_1_721 ec53995_4549_1_741) ec53995_4549_1_236 ec53995_4549_1_433 ec53995_4549_1_409 (Nat.mul (nat_lit 256) ec53995_4549_1_352) (ec53995_4549_1_1094 ec53995_4549_1_146 ec53995_4549_1_331 (nat_lit 3519) (ec53995_4549_1_1064 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_4549_1_2014)) (ec53995_4549_1_1086 ec53995_4549_1_338 ec53995_4549_1_352 (nat_lit 256) (ec53995_4549_1_1073 ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 ec53995_4549_1_1818)) (nat_lit 0) ((by decide +kernel)) ec53995_4549_1_2814

private theorem ec53995_4549_1_2858 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (ec53995_4549_1_838 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_934 ec53995_4549_1_818) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2557 p η C f ec53995_4549_1_818 (ec53995_4549_1_838 p) (ec53995_4549_1_2541 p η C f) (ec53995_4549_1_2674 p η C f)

private theorem ec53995_4549_1_2860 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_818 (ec53995_4549_1_2541 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_818 (ec53995_4549_1_838 p) (ec53995_4549_1_2541 p η C f) (ec53995_4549_1_2674 p η C f)

private theorem ec53995_4549_1_2866 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_338) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_851) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_851 ec53995_4549_1_338 (ec53995_4549_1_2387 p C f) (ec53995_4549_1_2759 p C f)

private theorem ec53995_4549_1_2867 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) ec53995_4549_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_851) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_851 ec53995_4549_1_338 (ec53995_4549_1_2387 p C f) (ec53995_4549_1_2759 p C f)

private theorem ec53995_4549_1_2869 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_851 (ec53995_4549_1_2387 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_851 ec53995_4549_1_338 (ec53995_4549_1_2387 p C f) (ec53995_4549_1_2759 p C f)

private theorem ec53995_4549_1_2873 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_667 p) (ec53995_4549_1_272 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1592 ec53995_4549_1_1627) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2499 p C f (ec53995_4549_1_667 p) (ec53995_4549_1_272 p) ec53995_4549_1_1592 ec53995_4549_1_1627 (ec53995_4549_1_2483 p C f ec53995_4549_1_971 (ec53995_4549_1_667 p) (ec53995_4549_1_2415 p C f) (ec53995_4549_1_2626 p C f)) (ec53995_4549_1_2502 p C f (ec53995_4549_1_169 p) ec53995_4549_1_1616 (nat_lit 50) (ec53995_4549_1_2608 p C f))

private theorem ec53995_4549_1_2875 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1592 ec53995_4549_1_1627) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2873 p C f (ec53995_4549_1_544 p)

private theorem ec53995_4549_1_2893 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1143 p) (Nat.add ec53995_4549_1_347 ec53995_4549_1_452) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1143 p) ec53995_4549_1_236 ec53995_4549_1_433 ec53995_4549_1_347 ec53995_4549_1_452 (ec53995_4549_1_1165 p ec53995_4549_1_146 ec53995_4549_1_293 (nat_lit 3519) (ec53995_4549_1_1162 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4549_1_2045 p))) (ec53995_4549_1_1167 p ec53995_4549_1_338 ec53995_4549_1_381 (nat_lit 256) (ec53995_4549_1_1144 p ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 (ec53995_4549_1_1855 p))) ec53995_4549_1_2848

private theorem ec53995_4549_1_2898 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1143 p) ec53995_4549_1_739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1143 p) (Nat.add ec53995_4549_1_703 ec53995_4549_1_739) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1143 p) ec53995_4549_1_703 ec53995_4549_1_739 Bool.true Bool.false (ec53995_4549_1_2893 p)

private theorem ec53995_4549_1_2901 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1577 ec53995_4549_1_1616) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2723 p C f (ec53995_4549_1_2608 p C f)

private theorem ec53995_4549_1_2923 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_208 p) ec53995_4549_1_1575 → @LE.le Real Real.instLE ec53995_4549_1_338 (ec53995_4549_1_208 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1553 ec53995_4549_1_1575) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2504 p C f ec53995_4549_1_338 (ec53995_4549_1_208 p) ec53995_4549_1_1553 ec53995_4549_1_1575 (ec53995_4549_1_2866 p C f)

private theorem ec53995_4549_1_2925 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec53995_4549_1_1996) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1996 Bool.false (nat_lit 2559) (ec53995_4549_1_2875 p C f)

private theorem ec53995_4549_1_2936 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1577 ec53995_4549_1_1616) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2901 p C f (ec53995_4549_1_2423 p)

private theorem ec53995_4549_1_2938 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_815 (ec53995_4549_1_2378 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_815 ec53995_4549_1_64 (ec53995_4549_1_2378 p C f) (ec53995_4549_1_2869 p C f)

private theorem ec53995_4549_1_2939 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_815) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_815 ec53995_4549_1_64 (ec53995_4549_1_2378 p C f) (ec53995_4549_1_2869 p C f)

private theorem ec53995_4549_1_2941 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) ec53995_4549_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_815) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_815 ec53995_4549_1_64 (ec53995_4549_1_2378 p C f) (ec53995_4549_1_2869 p C f)

private theorem ec53995_4549_1_2946 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1143 p) (Nat.add ec53995_4549_1_703 ec53995_4549_1_739) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2898 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1143 p) ec53995_4549_1_695 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_1143 p) ec53995_4549_1_338 (ec53995_4549_1_208 p) ec53995_4549_1_352 ec53995_4549_1_459 (ec53995_4549_1_1162 p ec53995_4549_1_0 ec53995_4549_1_338 ec53995_4549_1_358 (ec53995_4549_1_1855 p)) (ec53995_4549_1_1144 p ec53995_4549_1_80 (ec53995_4549_1_208 p) ec53995_4549_1_710 (ec53995_4549_1_1161 p)) (ec53995_4549_1_2418 p)))

private theorem ec53995_4549_1_2962 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1321 p) (Nat.add ec53995_4549_1_424 ec53995_4549_1_1155) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2748 p (ec53995_4549_1_1345 p ec53995_4549_1_474 ec53995_4549_1_846 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_1321 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_65 (nat_lit 0) ec53995_4549_1_385 (ec53995_4549_1_1347 p) (ec53995_4549_1_1331 p ec53995_4549_1_15 ec53995_4549_1_65 (ec53995_4549_1_431 p) (ec53995_4549_1_1953 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53995_4549_1_93 ec53995_4549_1_577 (Nat.add ec53995_4549_1_500 ec53995_4549_1_599) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_65 (nat_lit 0) (ec53995_4549_1_125 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4549_1_686) (ec53995_4549_1_677 (nat_lit 1) ec53995_4549_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53995_4549_1_1434) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_686 ec53995_4549_1_500 ec53995_4549_1_599 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_686 ec53995_4549_1_351 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_686 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_67 (nat_lit 0) ec53995_4549_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4549_1_686) (ec53995_4549_1_682 ec53995_4549_1_15 ec53995_4549_1_67 ec53995_4549_1_330 ec53995_4549_1_699) ec53995_4549_1_2526)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_686 ec53995_4549_1_152 ec53995_4549_1_65 ec53995_4549_1_369 ec53995_4549_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_686 ec53995_4549_1_67 ec53995_4549_1_267 (nat_lit 2) (ec53995_4549_1_677 ec53995_4549_1_15 ec53995_4549_1_67 ec53995_4549_1_330 ec53995_4549_1_699)) (ec53995_4549_1_682 (nat_lit 1) ec53995_4549_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53995_4549_1_1434) ec53995_4549_1_227))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_1321 p) (ec53995_4549_1_439 p) (ec53995_4549_1_633 p) ec53995_4549_1_621 ec53995_4549_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_1321 p) (ec53995_4549_1_157 p) ec53995_4549_1_65 ec53995_4549_1_266 ec53995_4549_1_413 (ec53995_4549_1_1330 p (nat_lit 1) (ec53995_4549_1_157 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4549_1_2090 p)) (ec53995_4549_1_1330 p ec53995_4549_1_15 ec53995_4549_1_65 (ec53995_4549_1_431 p) (ec53995_4549_1_1953 p))) (ec53995_4549_1_1331 p ec53995_4549_1_93 (ec53995_4549_1_633 p) (ec53995_4549_1_628 p) (ec53995_4549_1_1325 p)) (ec53995_4549_1_2510 p)))

private theorem ec53995_4549_1_2965 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_236 (ec53995_4549_1_296 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_301 (ec53995_4549_1_946 p) ec53995_4549_1_1235 ec53995_4549_1_236 (ec53995_4549_1_296 p) ec53995_4549_1_409 ec53995_4549_1_531 (ec53995_4549_1_1167 p ec53995_4549_1_146 ec53995_4549_1_331 (nat_lit 3519) (ec53995_4549_1_1144 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4549_1_2045 p))) (ec53995_4549_1_1165 p (ec53995_4549_1_208 p) ec53995_4549_1_455 (nat_lit 256) (ec53995_4549_1_1162 p ec53995_4549_1_80 (ec53995_4549_1_208 p) ec53995_4549_1_710 (ec53995_4549_1_1161 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_4549_1_2946 p)

private theorem ec53995_4549_1_2969 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_633 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_265 (ec53995_4549_1_1166 p) (Nat.add ec53995_4549_1_424 ec53995_4549_1_1155) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_633 p) (nat_lit 0) ec53995_4549_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4549_1_1321 p)) (ec53995_4549_1_1330 p ec53995_4549_1_93 (ec53995_4549_1_633 p) (ec53995_4549_1_628 p) (ec53995_4549_1_1325 p)) (nat_lit 0) ((by decide +kernel)) (ec53995_4549_1_2962 p)

private theorem ec53995_4549_1_2970 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_633 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_633 p) (ec53995_4549_1_2969 p)

private theorem ec53995_4549_1_2971 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 126719)) ec53995_4549_1_1987) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1987 Bool.false (nat_lit 126719) (ec53995_4549_1_2936 p C f)

private theorem ec53995_4549_1_2974 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_4549_1_64)) (Nat.mul (nat_lit 6) ec53995_4549_1_1543) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2508 p C f ec53995_4549_1_64 ec53995_4549_1_1543 (nat_lit 6) (ec53995_4549_1_2939 p C f)

private theorem ec53995_4549_1_2976 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_4549_1_64) (Nat.mul (nat_lit 256) ec53995_4549_1_1547) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2502 p C f ec53995_4549_1_64 ec53995_4549_1_1547 (nat_lit 256) (ec53995_4549_1_2941 p C f)

private theorem ec53995_4549_1_2984 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1068 p) (Nat.add ec53995_4549_1_347 ec53995_4549_1_452) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1068 p) ec53995_4549_1_236 (ec53995_4549_1_296 p) ec53995_4549_1_347 ec53995_4549_1_452 (ec53995_4549_1_1098 p ec53995_4549_1_146 ec53995_4549_1_293 (nat_lit 3519) (ec53995_4549_1_1071 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4549_1_2007 p))) (ec53995_4549_1_1097 p (ec53995_4549_1_208 p) ec53995_4549_1_381 (nat_lit 256) (ec53995_4549_1_1078 p ec53995_4549_1_0 (ec53995_4549_1_208 p) ec53995_4549_1_358 (ec53995_4549_1_1816 p))) (ec53995_4549_1_2965 p)

private theorem ec53995_4549_1_2989 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_799 (ec53995_4549_1_2533 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_799 (ec53995_4549_1_697 p η) (ec53995_4549_1_2533 p η C f) (ec53995_4549_1_2860 p η C f)

private theorem ec53995_4549_1_2993 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1068 p) ec53995_4549_1_739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1068 p) (Nat.add ec53995_4549_1_703 ec53995_4549_1_739) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1068 p) ec53995_4549_1_703 ec53995_4549_1_739 Bool.true Bool.false (ec53995_4549_1_2984 p)

private theorem ec53995_4549_1_2994 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1591 p) (Nat.add (nat_lit 0) ec53995_4549_1_385) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_1591 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_633 p) (nat_lit 0) ec53995_4549_1_385 (ec53995_4549_1_1598 p) (ec53995_4549_1_1584 p ec53995_4549_1_15 (ec53995_4549_1_633 p) (ec53995_4549_1_932 p) (ec53995_4549_1_2112 p)) (ec53995_4549_1_2970 p)

private theorem ec53995_4549_1_2995 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_778 (ec53995_4549_1_2368 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_778 ec53995_4549_1_67 (ec53995_4549_1_2368 p C f) (ec53995_4549_1_2938 p C f)

private theorem ec53995_4549_1_2996 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) ec53995_4549_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_778) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_778 ec53995_4549_1_67 (ec53995_4549_1_2368 p C f) (ec53995_4549_1_2938 p C f)

private theorem ec53995_4549_1_2997 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_778) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_778 ec53995_4549_1_67 (ec53995_4549_1_2368 p C f) (ec53995_4549_1_2938 p C f)

private theorem ec53995_4549_1_3008 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1591 p) ec53995_4549_1_850 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1591 p) (Nat.add ec53995_4549_1_474 ec53995_4549_1_850) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1600 p ec53995_4549_1_474 ec53995_4549_1_850 Bool.false Bool.false (ec53995_4549_1_2994 p)

private theorem ec53995_4549_1_3019 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_68 ec53995_4549_1_1478 → @Eq Real ec53995_4549_1_68 ec53995_4549_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1551 ec53995_4549_1_1478) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2498 p C f ec53995_4549_1_137 ec53995_4549_1_68 ec53995_4549_1_1551 ec53995_4549_1_1478 (ec53995_4549_1_2974 p C f)

private theorem ec53995_4549_1_3026 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1993 ec53995_4549_1_2204) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1993 ec53995_4549_1_2204 Bool.false Bool.false (ec53995_4549_1_2971 p C f)

private theorem ec53995_4549_1_3028 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53995_4549_1_67) (Nat.mul (nat_lit 2) ec53995_4549_1_1527) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2502 p C f ec53995_4549_1_67 ec53995_4549_1_1527 (nat_lit 2) (ec53995_4549_1_2996 p C f)

private theorem ec53995_4549_1_3031 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_4549_1_67)) (Nat.mul (nat_lit 6) ec53995_4549_1_1531) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2508 p C f ec53995_4549_1_67 ec53995_4549_1_1531 (nat_lit 6) (ec53995_4549_1_2997 p C f)

private theorem ec53995_4549_1_3035 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1068 p) (Nat.add ec53995_4549_1_703 ec53995_4549_1_739) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_2993 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1068 p) ec53995_4549_1_695 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_1068 p) (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) ec53995_4549_1_352 ec53995_4549_1_459 (ec53995_4549_1_1071 p ec53995_4549_1_0 (ec53995_4549_1_208 p) ec53995_4549_1_358 (ec53995_4549_1_1816 p)) (ec53995_4549_1_1078 p ec53995_4549_1_80 (ec53995_4549_1_169 p) (ec53995_4549_1_658 p) (ec53995_4549_1_1074 p)) (ec53995_4549_1_2423 p)))

private theorem ec53995_4549_1_3037 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_600 p C f) (ec53995_4549_1_965 p)) (Nat.add ec53995_4549_1_1607 ec53995_4549_1_1563) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2506 p C f (ec53995_4549_1_600 p C f) (ec53995_4549_1_965 p) ec53995_4549_1_1607 ec53995_4549_1_1563 (ec53995_4549_1_2485 p C f ec53995_4549_1_1021 (ec53995_4549_1_600 p C f) (ec53995_4549_1_2430 p C f) (ec53995_4549_1_2605 p C f)) (ec53995_4549_1_2757 p C f)

private theorem ec53995_4549_1_3052 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_743 (ec53995_4549_1_2352 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_743 ec53995_4549_1_65 (ec53995_4549_1_2352 p C f) (ec53995_4549_1_2995 p C f)

private theorem ec53995_4549_1_3053 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) ec53995_4549_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_743) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_743 ec53995_4549_1_65 (ec53995_4549_1_2352 p C f) (ec53995_4549_1_2995 p C f)

private theorem ec53995_4549_1_3054 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_743) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_743 ec53995_4549_1_65 (ec53995_4549_1_2352 p C f) (ec53995_4549_1_2995 p C f)

private theorem ec53995_4549_1_3057 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_236 (ec53995_4549_1_307 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_301 (ec53995_4549_1_882 p) ec53995_4549_1_1235 ec53995_4549_1_236 (ec53995_4549_1_307 p) ec53995_4549_1_409 ec53995_4549_1_531 (ec53995_4549_1_1097 p ec53995_4549_1_146 ec53995_4549_1_331 (nat_lit 3519) (ec53995_4549_1_1078 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4549_1_2007 p))) (ec53995_4549_1_1098 p (ec53995_4549_1_169 p) ec53995_4549_1_455 (nat_lit 256) (ec53995_4549_1_1071 p ec53995_4549_1_80 (ec53995_4549_1_169 p) (ec53995_4549_1_658 p) (ec53995_4549_1_1074 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_4549_1_3035 p)

private theorem ec53995_4549_1_3071 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_68) ec53995_4549_1_1470 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4549_1_138 ec53995_4549_1_68)) (Nat.add ec53995_4549_1_1540 ec53995_4549_1_1470) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2496 p C f ec53995_4549_1_138 ec53995_4549_1_68 ec53995_4549_1_1540 ec53995_4549_1_1470 (ec53995_4549_1_3031 p C f)

private theorem ec53995_4549_1_3075 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.add ec53995_4549_1_414 ec53995_4549_1_508) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1394 p) ec53995_4549_1_236 (ec53995_4549_1_307 p) ec53995_4549_1_414 ec53995_4549_1_508 (ec53995_4549_1_1405 p ec53995_4549_1_146 ec53995_4549_1_318 (nat_lit 3519) (ec53995_4549_1_1387 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756024)) (ec53995_4549_1_2134 p))) (ec53995_4549_1_1407 p (ec53995_4549_1_169 p) ec53995_4549_1_473 (nat_lit 256) (ec53995_4549_1_1402 p ec53995_4549_1_74 (ec53995_4549_1_169 p) (ec53995_4549_1_955 p) (ec53995_4549_1_1385 p))) (ec53995_4549_1_3057 p)

private theorem ec53995_4549_1_3080 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_4549_1_732) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1410 p ec53995_4549_1_732 Bool.true (nat_lit 49) (ec53995_4549_1_3075 p)

private theorem ec53995_4549_1_3087 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) ec53995_4549_1_772 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.add ec53995_4549_1_765 ec53995_4549_1_772) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1394 p) ec53995_4549_1_765 ec53995_4549_1_772 Bool.true Bool.false (ec53995_4549_1_3080 p)

private theorem ec53995_4549_1_3097 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_152 ec53995_4549_1_1537 → @Eq Real ec53995_4549_1_65 ec53995_4549_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1518 ec53995_4549_1_1537) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2499 p C f ec53995_4549_1_65 ec53995_4549_1_152 ec53995_4549_1_1518 ec53995_4549_1_1537 (ec53995_4549_1_3054 p C f)

private theorem ec53995_4549_1_3107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_751 (ec53995_4549_1_2530 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_751 (ec53995_4549_1_607 p η C f) (ec53995_4549_1_2530 p η C f) (ec53995_4549_1_2989 p η C f)

private theorem ec53995_4549_1_3113 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_1411 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_725) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_725 (ec53995_4549_1_1411 p C f) (ec53995_4549_1_2292 p) (ec53995_4549_1_3052 p C f)

private theorem ec53995_4549_1_3114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1411 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_725) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_725 (ec53995_4549_1_1411 p C f) (ec53995_4549_1_2292 p) (ec53995_4549_1_3052 p C f)

private theorem ec53995_4549_1_3117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_725 (ec53995_4549_1_2292 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_725 (ec53995_4549_1_1411 p C f) (ec53995_4549_1_2292 p) (ec53995_4549_1_3052 p C f)

private theorem ec53995_4549_1_3121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1394 p) (Nat.add ec53995_4549_1_765 ec53995_4549_1_772) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3087 p (ec53995_4549_1_1410 p ec53995_4549_1_734 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_1394 p) (ec53995_4549_1_272 p) (ec53995_4549_1_667 p) ec53995_4549_1_513 ec53995_4549_1_368 (ec53995_4549_1_1405 p (ec53995_4549_1_169 p) ec53995_4549_1_456 (nat_lit 50) (ec53995_4549_1_1387 p ec53995_4549_1_74 (ec53995_4549_1_169 p) (ec53995_4549_1_955 p) (ec53995_4549_1_1385 p))) (ec53995_4549_1_1402 p ec53995_4549_1_17 (ec53995_4549_1_667 p) ec53995_4549_1_395 (ec53995_4549_1_1979 p)) (ec53995_4549_1_544 p)))

private theorem ec53995_4549_1_3139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_965 p) (ec53995_4549_1_709 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1567 ec53995_4549_1_1604) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2835 p C f (ec53995_4549_1_2502 p C f (ec53995_4549_1_667 p) ec53995_4549_1_1593 (nat_lit 2) (ec53995_4549_1_2485 p C f ec53995_4549_1_971 (ec53995_4549_1_667 p) (ec53995_4549_1_2415 p C f) (ec53995_4549_1_2626 p C f)))

private theorem ec53995_4549_1_3140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1567 ec53995_4549_1_1604) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3139 p C f (ec53995_4549_1_836 p)

private theorem ec53995_4549_1_3144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_243 (ec53995_4549_1_713 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 756024) ec53995_4549_1_180 (ec53995_4549_1_1234 p) (Nat.add ec53995_4549_1_765 ec53995_4549_1_772) ec53995_4549_1_243 (ec53995_4549_1_713 p) (Nat.mul (nat_lit 87975) ec53995_4549_1_304) (Nat.mul (nat_lit 128) ec53995_4549_1_405) (ec53995_4549_1_1407 p ec53995_4549_1_146 ec53995_4549_1_304 (nat_lit 87975) (ec53995_4549_1_1402 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756024)) (ec53995_4549_1_2134 p))) (ec53995_4549_1_1405 p (ec53995_4549_1_667 p) ec53995_4549_1_405 (nat_lit 128) (ec53995_4549_1_1387 p ec53995_4549_1_17 (ec53995_4549_1_667 p) ec53995_4549_1_395 (ec53995_4549_1_1979 p))) (nat_lit 1) ((by decide +kernel)) (ec53995_4549_1_3121 p)

private theorem ec53995_4549_1_3146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_644 ec53995_4549_1_1290 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1411 p C f) ec53995_4549_1_644) (Nat.add ec53995_4549_1_1502 ec53995_4549_1_1290) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2506 p C f (ec53995_4549_1_1411 p C f) ec53995_4549_1_644 ec53995_4549_1_1502 ec53995_4549_1_1290 (ec53995_4549_1_3113 p C f)

private theorem ec53995_4549_1_3147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1591 p) (Nat.add ec53995_4549_1_474 ec53995_4549_1_850) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3008 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_1591 p) (ec53995_4549_1_777 p) (ec53995_4549_1_837 p) ec53995_4549_1_678 ec53995_4549_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_1591 p) (ec53995_4549_1_169 p) (ec53995_4549_1_633 p) ec53995_4549_1_487 ec53995_4549_1_413 (ec53995_4549_1_1585 p ec53995_4549_1_93 (ec53995_4549_1_169 p) (ec53995_4549_1_1432 p) (ec53995_4549_1_1587 p)) (ec53995_4549_1_1585 p ec53995_4549_1_15 (ec53995_4549_1_633 p) (ec53995_4549_1_932 p) (ec53995_4549_1_2112 p))) (ec53995_4549_1_1584 p (nat_lit 1) (ec53995_4549_1_837 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4549_1_2214 p)) (ec53995_4549_1_2602 p))

private theorem ec53995_4549_1_3149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_1350 p C f) ec53995_4549_1_1974 → @LE.le Real Real.instLE (ec53995_4549_1_1411 p C f) (ec53995_4549_1_1350 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1508 ec53995_4549_1_1974) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2504 p C f (ec53995_4549_1_1411 p C f) (ec53995_4549_1_1350 p C f) ec53995_4549_1_1508 ec53995_4549_1_1974 (ec53995_4549_1_3114 p C f)

private theorem ec53995_4549_1_3150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_792 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_700) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_700 (ec53995_4549_1_792 p) (ec53995_4549_1_2242 p) (ec53995_4549_1_3117 p C f)

private theorem ec53995_4549_1_3153 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_700 (ec53995_4549_1_2242 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_700 (ec53995_4549_1_792 p) (ec53995_4549_1_2242 p) (ec53995_4549_1_3117 p C f)

private theorem ec53995_4549_1_3154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_792 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_700) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_700 (ec53995_4549_1_792 p) (ec53995_4549_1_2242 p) (ec53995_4549_1_3117 p C f)

private theorem ec53995_4549_1_3175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_1975) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1975 Bool.false (nat_lit 1279) (ec53995_4549_1_3140 p C f)

private theorem ec53995_4549_1_3177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.add ec53995_4549_1_417 ec53995_4549_1_515) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1645 p) ec53995_4549_1_243 (ec53995_4549_1_713 p) ec53995_4549_1_417 ec53995_4549_1_515 (ec53995_4549_1_1657 p ec53995_4549_1_146 ec53995_4549_1_256 (nat_lit 87975) (ec53995_4549_1_1650 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 705336)) (ec53995_4549_1_2233 p))) (ec53995_4549_1_1655 p (ec53995_4549_1_667 p) ec53995_4549_1_491 (nat_lit 128) (ec53995_4549_1_1653 p ec53995_4549_1_84 (ec53995_4549_1_667 p) (ec53995_4549_1_1296 p) (ec53995_4549_1_1646 p))) (ec53995_4549_1_3144 p)

private theorem ec53995_4549_1_3180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.mul (Nat.succ (nat_lit 1)) ec53995_4549_1_726) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1659 p ec53995_4549_1_726 Bool.true (nat_lit 1) (ec53995_4549_1_3177 p)

private theorem ec53995_4549_1_3187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) ec53995_4549_1_764 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.add ec53995_4549_1_773 ec53995_4549_1_764) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1645 p) ec53995_4549_1_773 ec53995_4549_1_764 Bool.true Bool.false (ec53995_4549_1_3180 p)

private theorem ec53995_4549_1_3191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_837 p) ec53995_4549_1_1412 → @Eq Real (ec53995_4549_1_792 p) (ec53995_4549_1_837 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1490 ec53995_4549_1_1412) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2499 p C f (ec53995_4549_1_792 p) (ec53995_4549_1_837 p) ec53995_4549_1_1490 ec53995_4549_1_1412 (ec53995_4549_1_3154 p C f)

private theorem ec53995_4549_1_3198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_724 (ec53995_4549_1_2520 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_724 (ec53995_4549_1_1782 p C f) (ec53995_4549_1_2520 p η C f) (ec53995_4549_1_3107 p η C f)

private theorem ec53995_4549_1_3200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_655) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_655 ec53995_4549_1_68 (ec53995_4549_1_2216 p) (ec53995_4549_1_3153 p C f)

private theorem ec53995_4549_1_3202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) ec53995_4549_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_655) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_655 ec53995_4549_1_68 (ec53995_4549_1_2216 p) (ec53995_4549_1_3153 p C f)

private theorem ec53995_4549_1_3203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_655 (ec53995_4549_1_2216 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_655 ec53995_4549_1_68 (ec53995_4549_1_2216 p) (ec53995_4549_1_3153 p C f)

private theorem ec53995_4549_1_3215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE ec53995_4549_1_338 (ec53995_4549_1_208 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1553 ec53995_4549_1_1575) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2923 p C f (ec53995_4549_1_2485 p C f ec53995_4549_1_927 (ec53995_4549_1_208 p) (ec53995_4549_1_2403 p C f) (ec53995_4549_1_2651 p C f))

private theorem ec53995_4549_1_3222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2003 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1985 ec53995_4549_1_2003) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1985 ec53995_4549_1_2003 Bool.false Bool.false (ec53995_4549_1_3175 p C f)

private theorem ec53995_4549_1_3227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1645 p) (Nat.add ec53995_4549_1_773 ec53995_4549_1_764) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3187 p (ec53995_4549_1_1659 p ec53995_4549_1_720 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_1645 p) (ec53995_4549_1_709 p) (ec53995_4549_1_965 p) ec53995_4549_1_511 ec53995_4549_1_350 (ec53995_4549_1_1657 p (ec53995_4549_1_667 p) ec53995_4549_1_468 (nat_lit 2) (ec53995_4549_1_1650 p ec53995_4549_1_84 (ec53995_4549_1_667 p) (ec53995_4549_1_1296 p) (ec53995_4549_1_1646 p))) (ec53995_4549_1_1653 p ec53995_4549_1_49 (ec53995_4549_1_965 p) ec53995_4549_1_366 (ec53995_4549_1_2136 p)) (ec53995_4549_1_836 p)))

private theorem ec53995_4549_1_3233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1553 ec53995_4549_1_1575) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3215 p C f (ec53995_4549_1_2418 p)

private theorem ec53995_4549_1_3235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_625 (ec53995_4549_1_2201 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_625 ec53995_4549_1_66 (ec53995_4549_1_2201 p) (ec53995_4549_1_3203 p C f)

private theorem ec53995_4549_1_3236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_625) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_625 ec53995_4549_1_66 (ec53995_4549_1_2201 p) (ec53995_4549_1_3203 p C f)

private theorem ec53995_4549_1_3240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) ec53995_4549_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_625) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_625 ec53995_4549_1_66 (ec53995_4549_1_2201 p) (ec53995_4549_1_3203 p C f)

private theorem ec53995_4549_1_3255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_243 (ec53995_4549_1_1028 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 705336) ec53995_4549_1_164 (ec53995_4549_1_1582 p) (Nat.add ec53995_4549_1_773 ec53995_4549_1_764) ec53995_4549_1_243 (ec53995_4549_1_1028 p) (Nat.mul (nat_lit 87975) ec53995_4549_1_290) (Nat.mul (nat_lit 64) ec53995_4549_1_371) (ec53995_4549_1_1655 p ec53995_4549_1_146 ec53995_4549_1_290 (nat_lit 87975) (ec53995_4549_1_1653 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 705336)) (ec53995_4549_1_2233 p))) (ec53995_4549_1_1657 p (ec53995_4549_1_965 p) ec53995_4549_1_371 (nat_lit 64) (ec53995_4549_1_1650 p ec53995_4549_1_49 (ec53995_4549_1_965 p) ec53995_4549_1_366 (ec53995_4549_1_2136 p))) (nat_lit 1) ((by decide +kernel)) (ec53995_4549_1_3227 p)

private theorem ec53995_4549_1_3259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 126719)) ec53995_4549_1_1959) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1959 Bool.false (nat_lit 126719) (ec53995_4549_1_3233 p C f)

private theorem ec53995_4549_1_3262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_338 ec53995_4549_1_1554 → @Eq Real ec53995_4549_1_338 ec53995_4549_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1456 ec53995_4549_1_1554) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2498 p C f ec53995_4549_1_66 ec53995_4549_1_338 ec53995_4549_1_1456 ec53995_4549_1_1554 (ec53995_4549_1_3236 p C f)

private theorem ec53995_4549_1_3263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_589 (ec53995_4549_1_2174 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_589 (ec53995_4549_1_633 p) (ec53995_4549_1_2174 p) (ec53995_4549_1_3235 p C f)

private theorem ec53995_4549_1_3265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_633 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_589) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_589 (ec53995_4549_1_633 p) (ec53995_4549_1_2174 p) (ec53995_4549_1_3235 p C f)

private theorem ec53995_4549_1_3266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_633 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_589) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_589 (ec53995_4549_1_633 p) (ec53995_4549_1_2174 p) (ec53995_4549_1_3235 p C f)

private theorem ec53995_4549_1_3278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_698 (ec53995_4549_1_2513 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_698 (ec53995_4549_1_937 p) (ec53995_4549_1_2513 p η C f) (ec53995_4549_1_3198 p η C f)

private theorem ec53995_4549_1_3283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add ec53995_4549_1_465 ec53995_4549_1_584) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1764 p ec53995_4549_1_243 (ec53995_4549_1_1028 p) ec53995_4549_1_465 ec53995_4549_1_584 (ec53995_4549_1_1761 p ec53995_4549_1_146 ec53995_4549_1_392 (nat_lit 87975) (ec53995_4549_1_1755 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3687960)) (ec53995_4549_1_2364 p))) (ec53995_4549_1_1765 p (ec53995_4549_1_965 p) ec53995_4549_1_563 (nat_lit 64) (ec53995_4549_1_1752 p ec53995_4549_1_193 (ec53995_4549_1_965 p) ec53995_4549_1_1206 (ec53995_4549_1_1751 p))) (ec53995_4549_1_3255 p)

private theorem ec53995_4549_1_3284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.mul (Nat.succ (nat_lit 9)) ec53995_4549_1_823) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1760 p ec53995_4549_1_823 Bool.true (nat_lit 9) (ec53995_4549_1_3283 p)

private theorem ec53995_4549_1_3286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) ec53995_4549_1_540 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add ec53995_4549_1_878 ec53995_4549_1_540) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1759 p ec53995_4549_1_878 ec53995_4549_1_540 Bool.true Bool.true (ec53995_4549_1_3284 p)

private theorem ec53995_4549_1_3301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_439 p) ec53995_4549_1_1832 → @Eq Real (ec53995_4549_1_633 p) (ec53995_4549_1_439 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1447 ec53995_4549_1_1832) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2499 p C f (ec53995_4549_1_633 p) (ec53995_4549_1_439 p) ec53995_4549_1_1447 ec53995_4549_1_1832 (ec53995_4549_1_3266 p C f)

private theorem ec53995_4549_1_3306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_570 (ec53995_4549_1_2141 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_570 (ec53995_4549_1_837 p) (ec53995_4549_1_2141 p) (ec53995_4549_1_3263 p C f)

private theorem ec53995_4549_1_3307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_837 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_570) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_570 (ec53995_4549_1_837 p) (ec53995_4549_1_2141 p) (ec53995_4549_1_3263 p C f)

private theorem ec53995_4549_1_3308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_837 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_570) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_570 (ec53995_4549_1_837 p) (ec53995_4549_1_2141 p) (ec53995_4549_1_3263 p C f)

private theorem ec53995_4549_1_3323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add ec53995_4549_1_878 ec53995_4549_1_540) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3286 p (ec53995_4549_1_1760 p ec53995_4549_1_454 Bool.true (nat_lit 851077) (ec53995_4549_1_1764 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_1756 p)) (ec53995_4549_1_2394 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_4549_1_3342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_676 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_529) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_529 (ec53995_4549_1_676 p) (ec53995_4549_1_2093 p) (ec53995_4549_1_3306 p C f)

private theorem ec53995_4549_1_3344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_676 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_529) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_529 (ec53995_4549_1_676 p) (ec53995_4549_1_2093 p) (ec53995_4549_1_3306 p C f)

private theorem ec53995_4549_1_3346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_529 (ec53995_4549_1_2093 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_529 (ec53995_4549_1_676 p) (ec53995_4549_1_2093 p) (ec53995_4549_1_3306 p C f)

private theorem ec53995_4549_1_3347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_777 p) ec53995_4549_1_1944 → @Eq Real (ec53995_4549_1_837 p) (ec53995_4549_1_777 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1413 ec53995_4549_1_1944) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2499 p C f (ec53995_4549_1_837 p) (ec53995_4549_1_777 p) ec53995_4549_1_1413 ec53995_4549_1_1944 (ec53995_4549_1_3308 p C f)

private theorem ec53995_4549_1_3359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_651 (ec53995_4549_1_2417 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_651 (ec53995_4549_1_2132 p η C f) (ec53995_4549_1_2417 p η C f) (ec53995_4549_1_3278 p η C f)

private theorem ec53995_4549_1_3377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1591 p) (Nat.add ec53995_4549_1_528 ec53995_4549_1_1150) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1600 p ec53995_4549_1_528 ec53995_4549_1_1150 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1591 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_169 p) (nat_lit 0) ec53995_4549_1_475 (ec53995_4549_1_1598 p) (ec53995_4549_1_1584 p ec53995_4549_1_93 (ec53995_4549_1_169 p) (ec53995_4549_1_1432 p) (ec53995_4549_1_1587 p)) (ec53995_4549_1_2656 p)) (ec53995_4549_1_3147 p)

private theorem ec53995_4549_1_3384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_492 (ec53995_4549_1_2011 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_492 (ec53995_4549_1_877 p) (ec53995_4549_1_2011 p) (ec53995_4549_1_3346 p C f)

private theorem ec53995_4549_1_3388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_877 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_492) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_492 (ec53995_4549_1_877 p) (ec53995_4549_1_2011 p) (ec53995_4549_1_3346 p C f)

private theorem ec53995_4549_1_3389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_492) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_492 (ec53995_4549_1_877 p) (ec53995_4549_1_2011 p) (ec53995_4549_1_3346 p C f)

private theorem ec53995_4549_1_3400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_169 p) (ec53995_4549_1_633 p)) (Nat.add ec53995_4549_1_1616 ec53995_4549_1_1445) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2506 p C f (ec53995_4549_1_169 p) (ec53995_4549_1_633 p) ec53995_4549_1_1616 ec53995_4549_1_1445 (ec53995_4549_1_2608 p C f) (ec53995_4549_1_3265 p C f)

private theorem ec53995_4549_1_3419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_837 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_265 (ec53995_4549_1_1535 p) (ec53995_4549_1_539 ec53995_4549_1_1150) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_837 p) (nat_lit 0) ec53995_4549_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4549_1_1591 p)) (ec53995_4549_1_1585 p (nat_lit 1) (ec53995_4549_1_837 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4549_1_2214 p)) (nat_lit 0) ((by decide +kernel)) (ec53995_4549_1_3377 p)

private theorem ec53995_4549_1_3420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec53995_4549_1_837 p) (ec53995_4549_1_792 p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_792 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_837 p) (ec53995_4549_1_792 p) (ec53995_4549_1_3419 p)

private theorem ec53995_4549_1_3434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_382 (ec53995_4549_1_1918 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_382 (ec53995_4549_1_737 p) (ec53995_4549_1_1918 p) (ec53995_4549_1_3384 p C f)

private theorem ec53995_4549_1_3437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_737 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_382) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_382 (ec53995_4549_1_737 p) (ec53995_4549_1_1918 p) (ec53995_4549_1_3384 p C f)

private theorem ec53995_4549_1_3438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_737 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_382) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_382 (ec53995_4549_1_737 p) (ec53995_4549_1_1918 p) (ec53995_4549_1_3384 p C f)

private theorem ec53995_4549_1_3451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_792 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3420 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_792 p) (ec53995_4549_1_837 p) (ec53995_4549_1_2398 p))

private theorem ec53995_4549_1_3458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec53995_4549_1_792 p) (ec53995_4549_1_737 p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_737 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_792 p) (ec53995_4549_1_737 p) (ec53995_4549_1_3451 p)

private theorem ec53995_4549_1_3463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_737 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3458 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_737 p) (ec53995_4549_1_792 p) (ec53995_4549_1_1500 p))

private theorem ec53995_4549_1_3470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_615 (ec53995_4549_1_2399 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_615 (ec53995_4549_1_1433 p η) (ec53995_4549_1_2399 p η C f) (ec53995_4549_1_3359 p η C f)

private theorem ec53995_4549_1_3483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1756 p) (Nat.add ec53995_4549_1_1215 ec53995_4549_1_1219) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1759 p ec53995_4549_1_1215 ec53995_4549_1_1219 Bool.true Bool.true (ec53995_4549_1_1759 p ec53995_4549_1_579 ec53995_4549_1_844 Bool.false Bool.true (ec53995_4549_1_1760 p ec53995_4549_1_505 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_1756 p) ec53995_4549_1_222 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_449 (nat_lit 0) (ec53995_4549_1_1755 p ec53995_4549_1_30 ec53995_4549_1_222 ec53995_4549_1_390 (ec53995_4549_1_2271 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4549_1_1756 p)) ec53995_4549_1_432)) (ec53995_4549_1_1760 p ec53995_4549_1_780 Bool.true (nat_lit 4095) (ec53995_4549_1_1764 p ec53995_4549_1_643 ec53995_4549_1_242 ec53995_4549_1_553 ec53995_4549_1_488 (ec53995_4549_1_1761 p ec53995_4549_1_620 ec53995_4549_1_512 (nat_lit 10) (ec53995_4549_1_1755 p ec53995_4549_1_72 ec53995_4549_1_620 ec53995_4549_1_675 (ec53995_4549_1_2160 p))) (ec53995_4549_1_1765 p ec53995_4549_1_146 ec53995_4549_1_378 (nat_lit 7) (ec53995_4549_1_2394 p)) ec53995_4549_1_2479))) (ec53995_4549_1_3323 p)

private theorem ec53995_4549_1_3484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1685 p) (Nat.add (nat_lit 0) ec53995_4549_1_385) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_1685 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_737 p) (nat_lit 0) ec53995_4549_1_385 (ec53995_4549_1_1688 p) (ec53995_4549_1_1682 p ec53995_4549_1_15 (ec53995_4549_1_737 p) (ec53995_4549_1_1119 p) (ec53995_4549_1_2144 p)) (ec53995_4549_1_3463 p)

private theorem ec53995_4549_1_3491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_1009 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_273) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_273 (ec53995_4549_1_1009 p) (ec53995_4549_1_1674 p) (ec53995_4549_1_3434 p C f)

private theorem ec53995_4549_1_3494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1009 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_273) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_273 (ec53995_4549_1_1009 p) (ec53995_4549_1_1674 p) (ec53995_4549_1_3434 p C f)

private theorem ec53995_4549_1_3496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_273 (ec53995_4549_1_1674 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_273 (ec53995_4549_1_1009 p) (ec53995_4549_1_1674 p) (ec53995_4549_1_3434 p C f)

private theorem ec53995_4549_1_3498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_67 ec53995_4549_1_1527 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_737 p) ec53995_4549_1_67) (Nat.add ec53995_4549_1_1336 ec53995_4549_1_1527) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2506 p C f (ec53995_4549_1_737 p) ec53995_4549_1_67 ec53995_4549_1_1336 ec53995_4549_1_1527 (ec53995_4549_1_3438 p C f)

private theorem ec53995_4549_1_3500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_792 p) ec53995_4549_1_1487 → @Eq Real (ec53995_4549_1_737 p) (ec53995_4549_1_792 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1327 ec53995_4549_1_1487) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2499 p C f (ec53995_4549_1_737 p) (ec53995_4549_1_792 p) ec53995_4549_1_1327 ec53995_4549_1_1487 (ec53995_4549_1_3437 p C f)

private theorem ec53995_4549_1_3501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1685 p) ec53995_4549_1_1170 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1685 p) (Nat.add ec53995_4549_1_474 ec53995_4549_1_1170) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1693 p ec53995_4549_1_474 ec53995_4549_1_1170 Bool.true Bool.false (ec53995_4549_1_3484 p)

private theorem ec53995_4549_1_3521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) ec53995_4549_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_203 ec53995_4549_1_620 (ec53995_4549_1_1464 p) (ec53995_4549_1_3496 p C f)

private theorem ec53995_4549_1_3524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_203 (ec53995_4549_1_1464 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_203 ec53995_4549_1_620 (ec53995_4549_1_1464 p) (ec53995_4549_1_3496 p C f)

private theorem ec53995_4549_1_3526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_203 ec53995_4549_1_620 (ec53995_4549_1_1464 p) (ec53995_4549_1_3496 p C f)

private theorem ec53995_4549_1_3528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_826 p) ec53995_4549_1_1866 → @Eq Real (ec53995_4549_1_1009 p) (ec53995_4549_1_826 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1304 ec53995_4549_1_1866) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2499 p C f (ec53995_4549_1_1009 p) (ec53995_4549_1_826 p) ec53995_4549_1_1304 ec53995_4549_1_1866 (ec53995_4549_1_3494 p C f)

private theorem ec53995_4549_1_3534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_676 p) (ec53995_4549_1_317 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1629 ec53995_4549_1_1377) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2498 p C f (ec53995_4549_1_317 p) (ec53995_4549_1_676 p) ec53995_4549_1_1629 ec53995_4549_1_1377 (ec53995_4549_1_2508 p C f (ec53995_4549_1_169 p) ec53995_4549_1_1618 (nat_lit 200) (ec53995_4549_1_2483 p C f ec53995_4549_1_1045 (ec53995_4549_1_169 p) (ec53995_4549_1_2466 p C f) (ec53995_4549_1_2486 p C f))) (ec53995_4549_1_3344 p C f)

private theorem ec53995_4549_1_3536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1629 ec53995_4549_1_1377) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3534 p C f (ec53995_4549_1_545 p)

private theorem ec53995_4549_1_3539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_811 (ec53995_4549_1_965 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3687960) ec53995_4549_1_262 (ec53995_4549_1_1691 p) (Nat.add ec53995_4549_1_1215 ec53995_4549_1_1219) ec53995_4549_1_811 (ec53995_4549_1_965 p) (Nat.add ec53995_4549_1_460 ec53995_4549_1_548) (ec53995_4549_1_342 ec53995_4549_1_193) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_1756 p) ec53995_4549_1_222 ec53995_4549_1_639 ec53995_4549_1_460 ec53995_4549_1_548 (ec53995_4549_1_1752 p ec53995_4549_1_30 ec53995_4549_1_222 ec53995_4549_1_390 (ec53995_4549_1_2271 p)) (ec53995_4549_1_1765 p ec53995_4549_1_620 ec53995_4549_1_518 (nat_lit 64) (ec53995_4549_1_1752 p ec53995_4549_1_72 ec53995_4549_1_620 ec53995_4549_1_675 (ec53995_4549_1_2160 p)))) (ec53995_4549_1_1755 p ec53995_4549_1_193 (ec53995_4549_1_965 p) ec53995_4549_1_1206 (ec53995_4549_1_1751 p)) (nat_lit 639) ((by decide +kernel)) (ec53995_4549_1_3483 p)

private theorem ec53995_4549_1_3548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_596 (ec53995_4549_1_2365 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_596 (ec53995_4549_1_1891 p η C f) (ec53995_4549_1_2365 p η C f) (ec53995_4549_1_3470 p η C f)

private theorem ec53995_4549_1_3554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_83 (ec53995_4549_1_1277 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_83 (ec53995_4549_1_157 p) (ec53995_4549_1_1277 p) (ec53995_4549_1_3524 p C f)

private theorem ec53995_4549_1_3557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_83) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_83 (ec53995_4549_1_157 p) (ec53995_4549_1_1277 p) (ec53995_4549_1_3524 p C f)

private theorem ec53995_4549_1_3558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_83) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_83 (ec53995_4549_1_157 p) (ec53995_4549_1_1277 p) (ec53995_4549_1_3524 p C f)

private theorem ec53995_4549_1_3559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 17) ec53995_4549_1_620) (Nat.mul (nat_lit 17) ec53995_4549_1_1263) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2514 p C f (nat_lit 17) (ec53995_4549_1_3521 p C f)

private theorem ec53995_4549_1_3560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_4549_1_620)) (Nat.mul (nat_lit 594) ec53995_4549_1_1244) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2508 p C f ec53995_4549_1_620 ec53995_4549_1_1244 (nat_lit 594) (ec53995_4549_1_3526 p C f)

private theorem ec53995_4549_1_3561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53995_4549_1_620) (Nat.mul (nat_lit 100) ec53995_4549_1_1263) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2514 p C f (nat_lit 100) (ec53995_4549_1_3521 p C f)

private theorem ec53995_4549_1_3565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_67 ec53995_4549_1_1527 → @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1244 ec53995_4549_1_1527) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2498 p C f ec53995_4549_1_620 ec53995_4549_1_67 ec53995_4549_1_1244 ec53995_4549_1_1527 (ec53995_4549_1_3526 p C f)

private theorem ec53995_4549_1_3568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4549_1_937 p) ec53995_4549_1_223 → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4549_1_937 p) ec53995_4549_1_223) (ec53995_4549_1_965 p) ec53995_4549_1_811 (ec53995_4549_1_77 (nat_lit 64) (ec53995_4549_1_937 p) ec53995_4549_1_146 (ec53995_4549_1_2431 p)) (ec53995_4549_1_3539 p)

private theorem ec53995_4549_1_3569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4549_1_223 (ec53995_4549_1_937 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_4549_1_937 p) ec53995_4549_1_223 (ec53995_4549_1_3568 p)

private theorem ec53995_4549_1_3571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_1935) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1935 Bool.false (nat_lit 1279) (ec53995_4549_1_3536 p C f)

private theorem ec53995_4549_1_3574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) ec53995_4549_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 ec53995_4549_1_61) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f ec53995_4549_1_61 ec53995_4549_1_146 (ec53995_4549_1_1040 p) (ec53995_4549_1_3554 p C f)

private theorem ec53995_4549_1_3575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f) ec53995_4549_1_61 (ec53995_4549_1_1040 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2482 p C f ec53995_4549_1_61 ec53995_4549_1_146 (ec53995_4549_1_1040 p) (ec53995_4549_1_3554 p C f)

private theorem ec53995_4549_1_3577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 ec53995_4549_1_61) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f ec53995_4549_1_61 ec53995_4549_1_146 (ec53995_4549_1_1040 p) (ec53995_4549_1_3554 p C f)

private theorem ec53995_4549_1_3580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_65 ec53995_4549_1_1520 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) ec53995_4549_1_65) (Nat.add ec53995_4549_1_1214 ec53995_4549_1_1520) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2506 p C f (ec53995_4549_1_157 p) ec53995_4549_1_65 ec53995_4549_1_1214 ec53995_4549_1_1520 (ec53995_4549_1_3557 p C f)

private theorem ec53995_4549_1_3582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_676 p)) ec53995_4549_1_1390 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_676 p))) (Nat.add ec53995_4549_1_1227 ec53995_4549_1_1390) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2496 p C f (ec53995_4549_1_157 p) (ec53995_4549_1_676 p) ec53995_4549_1_1227 ec53995_4549_1_1390 (ec53995_4549_1_3558 p C f)

private theorem ec53995_4549_1_3584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_139 ec53995_4549_1_1559 → @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1289 ec53995_4549_1_1559) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2504 p C f ec53995_4549_1_647 ec53995_4549_1_139 ec53995_4549_1_1289 ec53995_4549_1_1559 (ec53995_4549_1_3560 p C f)

private theorem ec53995_4549_1_3585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1367 p) (Nat.add ec53995_4549_1_321 ec53995_4549_1_320) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_1376 p ec53995_4549_1_223 (ec53995_4549_1_937 p) ec53995_4549_1_321 ec53995_4549_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_1367 p) ec53995_4549_1_146 ec53995_4549_1_159 (nat_lit 18446744073709551616) (ec53995_4549_1_1374 p (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec53995_4549_1_1978 p))) (ec53995_4549_1_1365 p ec53995_4549_1_54 (ec53995_4549_1_937 p) ec53995_4549_1_357 (ec53995_4549_1_1369 p)) (ec53995_4549_1_3569 p)

private theorem ec53995_4549_1_3586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1367 p) ec53995_4549_1_430 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1367 p) (Nat.add ec53995_4549_1_581 ec53995_4549_1_430) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_1367 p) ec53995_4549_1_581 ec53995_4549_1_430 Bool.true Bool.true (ec53995_4549_1_3585 p)

private theorem ec53995_4549_1_3590 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1367 p) (Nat.add ec53995_4549_1_581 ec53995_4549_1_430) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3586 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_1367 p) ec53995_4549_1_281 Bool.true (nat_lit 18446744073709551614) (ec53995_4549_1_1376 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_1367 p)) (ec53995_4549_1_2102 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_4549_1_3594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real ec53995_4549_1_65 ec53995_4549_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1518 ec53995_4549_1_1537) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3097 p C f (ec53995_4549_1_3028 p C f)

private theorem ec53995_4549_1_3596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_562 (ec53995_4549_1_2356 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_562 (ec53995_4549_1_383 p C f) (ec53995_4549_1_2356 p η C f) (ec53995_4549_1_3548 p η C f)

private theorem ec53995_4549_1_3602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1518 ec53995_4549_1_1537) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3594 p C f ec53995_4549_1_227

private theorem ec53995_4549_1_3605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (ec53995_4549_1_953 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_1096 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2485 p C f (nat_lit 1) (ec53995_4549_1_953 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26190484)) (ec53995_4549_1_3575 p C f)

private theorem ec53995_4549_1_3606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_953 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_1096 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2483 p C f (nat_lit 1) (ec53995_4549_1_953 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26190484)) (ec53995_4549_1_3575 p C f)

private theorem ec53995_4549_1_3607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_4549_1_146)) (Nat.mul (nat_lit 69) ec53995_4549_1_1188) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2508 p C f ec53995_4549_1_146 ec53995_4549_1_1188 (nat_lit 69) (ec53995_4549_1_3577 p C f)

private theorem ec53995_4549_1_3608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2196 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1950 ec53995_4549_1_2196) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1950 ec53995_4549_1_2196 Bool.false Bool.false (ec53995_4549_1_3571 p C f)

private theorem ec53995_4549_1_3611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec53995_4549_1_146 (ec53995_4549_1_937 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73786976294838206468) ec53995_4549_1_91 (ec53995_4549_1_1262 p) (Nat.add ec53995_4549_1_581 ec53995_4549_1_430) ec53995_4549_1_146 (ec53995_4549_1_937 p) ec53995_4549_1_189 (ec53995_4549_1_127 ec53995_4549_1_54) (ec53995_4549_1_2102 p) (ec53995_4549_1_1374 p ec53995_4549_1_54 (ec53995_4549_1_937 p) ec53995_4549_1_357 (ec53995_4549_1_1369 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec53995_4549_1_3590 p)

private theorem ec53995_4549_1_3613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_555 p C f) (ec53995_4549_1_937 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_555 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_937 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ (ec53995_4549_1_591 p C f (ec53995_4549_1_937 p)).1 (ec53995_4549_1_3611 p)

private theorem ec53995_4549_1_3618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1985 ec53995_4549_1_2003) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3222 p C f (ec53995_4549_1_2925 p C f)

private theorem ec53995_4549_1_3619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add (nat_lit 0) ec53995_4549_1_1199) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2501 p C f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_1199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_2484 p C f)) (ec53995_4549_1_3574 p C f)

private theorem ec53995_4549_1_3620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add (nat_lit 0) ec53995_4549_1_1199) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3619 p C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53995_4549_1_3623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_1936) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1936 Bool.false (nat_lit 1279) (ec53995_4549_1_3602 p C f)

private theorem ec53995_4549_1_3626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_654 ec53995_4549_1_1292 → @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1220 ec53995_4549_1_1292) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2501 p C f ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_1220 ec53995_4549_1_1292 (ec53995_4549_1_3607 p C f)

private theorem ec53995_4549_1_3628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_1009 p) ec53995_4549_1_1286 → @Eq Real (ec53995_4549_1_953 p) (ec53995_4549_1_1009 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1134 ec53995_4549_1_1286) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2499 p C f (ec53995_4549_1_953 p) (ec53995_4549_1_1009 p) ec53995_4549_1_1134 ec53995_4549_1_1286 (ec53995_4549_1_3606 p C f)

private theorem ec53995_4549_1_3630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real ec53995_4549_1_338 ec53995_4549_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1456 ec53995_4549_1_1554) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3262 p C f (ec53995_4549_1_2867 p C f)

private theorem ec53995_4549_1_3633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1456 ec53995_4549_1_1554) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3630 p C f ec53995_4549_1_590

private theorem ec53995_4549_1_3637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE (ec53995_4549_1_1411 p C f) (ec53995_4549_1_1350 p C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1508 ec53995_4549_1_1974) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3149 p C f (ec53995_4549_1_3037 p C f)

private theorem ec53995_4549_1_3647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1724240)) ec53995_4549_1_1210) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1210 Bool.true (nat_lit 1724240) (ec53995_4549_1_3620 p C f)

private theorem ec53995_4549_1_3654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_522 (ec53995_4549_1_2310 p η C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_522 (ec53995_4549_1_1426 p) (ec53995_4549_1_2310 p η C f) (ec53995_4549_1_3596 p η C f)

private theorem ec53995_4549_1_3655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_1685 p) (Nat.add ec53995_4549_1_474 ec53995_4549_1_1170) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3501 p (ec53995_4549_1_1693 p ec53995_4549_1_528 ec53995_4549_1_858 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_1685 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_67 (nat_lit 0) ec53995_4549_1_475 (ec53995_4549_1_1688 p) (ec53995_4549_1_1682 p ec53995_4549_1_93 ec53995_4549_1_67 (ec53995_4549_1_1544 p) (ec53995_4549_1_1679 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_67 ec53995_4549_1_2526)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_1685 p) (ec53995_4549_1_826 p) (ec53995_4549_1_1009 p) ec53995_4549_1_687 ec53995_4549_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_1685 p) (ec53995_4549_1_737 p) ec53995_4549_1_67 ec53995_4549_1_413 ec53995_4549_1_487 (ec53995_4549_1_1687 p ec53995_4549_1_15 (ec53995_4549_1_737 p) (ec53995_4549_1_1119 p) (ec53995_4549_1_2144 p)) (ec53995_4549_1_1687 p ec53995_4549_1_93 ec53995_4549_1_67 (ec53995_4549_1_1544 p) (ec53995_4549_1_1679 p))) (ec53995_4549_1_1682 p (nat_lit 1) (ec53995_4549_1_1009 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4549_1_2268 p)) (ec53995_4549_1_2610 p)))

private theorem ec53995_4549_1_3657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_1860 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1949 ec53995_4549_1_1860) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1949 ec53995_4549_1_1860 Bool.false Bool.false (ec53995_4549_1_3623 p C f)

private theorem ec53995_4549_1_3659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 126719)) ec53995_4549_1_1908) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1908 Bool.false (nat_lit 126719) (ec53995_4549_1_3633 p C f)

private theorem ec53995_4549_1_3660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real ec53995_4549_1_68 ec53995_4549_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1551 ec53995_4549_1_1478) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3019 p C f (ec53995_4549_1_3202 p C f)

private theorem ec53995_4549_1_3663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1551 ec53995_4549_1_1478) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3660 p C f ec53995_4549_1_218

private theorem ec53995_4549_1_3668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_1009 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_265 (ec53995_4549_1_1610 p) (ec53995_4549_1_501 ec53995_4549_1_1170) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_1009 p) (nat_lit 0) ec53995_4549_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4549_1_1685 p)) (ec53995_4549_1_1687 p (nat_lit 1) (ec53995_4549_1_1009 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4549_1_2268 p)) (nat_lit 0) ((by decide +kernel)) (ec53995_4549_1_3655 p)

private theorem ec53995_4549_1_3669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec53995_4549_1_1009 p) (ec53995_4549_1_953 p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_953 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_1009 p) (ec53995_4549_1_953 p) (ec53995_4549_1_3668 p)

private theorem ec53995_4549_1_3670 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_953 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_3669 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_953 p) (ec53995_4549_1_1009 p) (ec53995_4549_1_1733 p))

private theorem ec53995_4549_1_3671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_953 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_953 p) (ec53995_4549_1_3670 p)

private theorem ec53995_4549_1_3672 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_555 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_913 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec53995_4549_1_555 p C f) (ec53995_4549_1_913 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53995_4549_1_499 p C f) (ec53995_4549_1_848 p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection.deg p C ec_h0 ec_h1 t f hf)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53995_4549_1_499 p C f)).1 (ec53995_4549_1_3671 p)

private theorem ec53995_4549_1_3678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 126719)) ec53995_4549_1_1922) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1922 Bool.false (nat_lit 126719) (ec53995_4549_1_3663 p C f)

private theorem ec53995_4549_1_3686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4549_1_138 ec53995_4549_1_68)) (Nat.add ec53995_4549_1_1540 ec53995_4549_1_1470) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3071 p C f (ec53995_4549_1_3200 p C f)

private theorem ec53995_4549_1_3692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_490 (ec53995_4549_1_2168 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_490 (ec53995_4549_1_1948 p η C f) (ec53995_4549_1_2168 p C f) (ec53995_4549_1_3654 p η C f)

private theorem ec53995_4549_1_3707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_1968 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1933 ec53995_4549_1_1968) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1933 ec53995_4549_1_1968 Bool.false Bool.false (ec53995_4549_1_3678 p C f)

private theorem ec53995_4549_1_3713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) ec53995_4549_1_66 ec53995_4549_1_1459 → @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1907 ec53995_4549_1_1459) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2498 p C f ec53995_4549_1_346 ec53995_4549_1_66 ec53995_4549_1_1907 ec53995_4549_1_1459 (ec53995_4549_1_3686 p C f)

private theorem ec53995_4549_1_3719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE (ec53995_4549_1_600 p C f) (ec53995_4549_1_953 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1603 ec53995_4549_1_1127) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2504 p C f (ec53995_4549_1_600 p C f) (ec53995_4549_1_953 p) ec53995_4549_1_1603 ec53995_4549_1_1127 (ec53995_4549_1_2483 p C f ec53995_4549_1_1021 (ec53995_4549_1_600 p C f) (ec53995_4549_1_2430 p C f) (ec53995_4549_1_2605 p C f)) (ec53995_4549_1_3605 p C f)

private theorem ec53995_4549_1_3726 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f) ec53995_4549_1_400 (ec53995_4549_1_2095 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2555 p η C f ec53995_4549_1_400 (ec53995_4549_1_1519 p) (ec53995_4549_1_2095 p C f) (ec53995_4549_1_3692 p η C f)

private theorem ec53995_4549_1_3740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17621302746702834852128358400) ec53995_4549_1_934 (ec53995_4549_1_2554 p η C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_1393 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_934 ec53995_4549_1_289) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2564 p η C f ec53995_4549_1_289 (ec53995_4549_1_1393 p C f) (ec53995_4549_1_1963 p C f) (ec53995_4549_1_3726 p η C f)

private theorem ec53995_4549_1_3756 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 131072) (ec53995_4549_1_1393 p C f))) (Nat.mul (nat_lit 131072) ec53995_4549_1_1129) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2573 p η C f (ec53995_4549_1_1393 p C f) ec53995_4549_1_1129 (nat_lit 131072) (ec53995_4549_1_3740 p η C f)

private theorem ec53995_4549_1_3768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_737 p) ec53995_4549_1_67) (Nat.add ec53995_4549_1_1336 ec53995_4549_1_1527) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3498 p C f (ec53995_4549_1_2996 p C f)

private theorem ec53995_4549_1_3776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_792 p) (ec53995_4549_1_837 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1490 ec53995_4549_1_1412) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3191 p C f (ec53995_4549_1_3307 p C f)

private theorem ec53995_4549_1_3784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2559 p η C f) (ec53995_4549_1_838 p) ec53995_4549_1_1485 → @LT.lt Real Real.instLT (ec53995_4549_1_1416 p C f) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1183 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2566 p η C f (ec53995_4549_1_1416 p C f) (ec53995_4549_1_838 p) ec53995_4549_1_1183 ec53995_4549_1_1485 (ec53995_4549_1_3756 p η C f)

private theorem ec53995_4549_1_3788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1490 ec53995_4549_1_1412) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3776 p C f (ec53995_4549_1_2398 p)

private theorem ec53995_4549_1_3796 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1244 ec53995_4549_1_1527) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3565 p C f (ec53995_4549_1_2996 p C f)

private theorem ec53995_4549_1_3799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1244 ec53995_4549_1_1527) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3796 p C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53995_4549_1_3806 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_1867) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1867 Bool.false (nat_lit 1279) (ec53995_4549_1_3788 p C f)

private theorem ec53995_4549_1_3807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1289 ec53995_4549_1_1559) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3584 p C f (ec53995_4549_1_2976 p C f)

private theorem ec53995_4549_1_3810 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1289 ec53995_4549_1_1559) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3807 p C f ec53995_4549_1_442

private theorem ec53995_4549_1_3826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 756479)) ec53995_4549_1_1845) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1845 Bool.false (nat_lit 756479) (ec53995_4549_1_3799 p C f)

private theorem ec53995_4549_1_3832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 2969)) ec53995_4549_1_1871) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1871 Bool.false (nat_lit 2969) (ec53995_4549_1_3810 p C f)

private theorem ec53995_4549_1_3835 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1877 ec53995_4549_1_2151) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1877 ec53995_4549_1_2151 Bool.false Bool.false (ec53995_4549_1_3806 p C f)

private theorem ec53995_4549_1_3838 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_737 p) (ec53995_4549_1_792 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1327 ec53995_4549_1_1487) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3500 p C f (ec53995_4549_1_3150 p C f)

private theorem ec53995_4549_1_3840 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1327 ec53995_4549_1_1487) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3838 p C f (ec53995_4549_1_1500 p)

private theorem ec53995_4549_1_3847 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) ec53995_4549_1_65) (Nat.add ec53995_4549_1_1214 ec53995_4549_1_1520) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3580 p C f (ec53995_4549_1_3053 p C f)

private theorem ec53995_4549_1_3861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_1923 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1882 ec53995_4549_1_1923) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1882 ec53995_4549_1_1923 Bool.false Bool.false (ec53995_4549_1_3832 p C f)

private theorem ec53995_4549_1_3865 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_1835) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1835 Bool.false (nat_lit 1279) (ec53995_4549_1_3840 p C f)

private theorem ec53995_4549_1_3868 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_1411 p C f) ec53995_4549_1_644) (Nat.add ec53995_4549_1_1502 ec53995_4549_1_1290) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3146 p C f (ec53995_4549_1_3559 p C f)

private theorem ec53995_4549_1_3884 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_837 p) (ec53995_4549_1_777 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1413 ec53995_4549_1_1944) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3347 p C f (ec53995_4549_1_3400 p C f)

private theorem ec53995_4549_1_3892 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_877 p)) ec53995_4549_1_1358 → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 26190484) ec53995_4549_1_1096 (Nat.add (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) (Nat.mul (Nat.succ n) (Nat.add ec53995_4549_1_1358 ec53995_4549_1_1836)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1586 p C f) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1146 (ec53995_4549_1_2473 p C f) (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) (ec53995_4549_1_1586 p C f) (ec53995_4549_1_877 p) ec53995_4549_1_1836 ec53995_4549_1_1358 (ec53995_4549_1_3868 p C f)

private theorem ec53995_4549_1_3899 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1413 ec53995_4549_1_1944) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3884 p C f (ec53995_4549_1_2602 p)

private theorem ec53995_4549_1_3910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT (ec53995_4549_1_1416 p C f) (ec53995_4549_1_838 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1183 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3784 p η C f (ec53995_4549_1_2858 p η C f)

private theorem ec53995_4549_1_3912 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_2069) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_2069 Bool.false (nat_lit 1279) (ec53995_4549_1_3899 p C f)

private theorem ec53995_4549_1_3921 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_676 p))) (Nat.add ec53995_4549_1_1227 ec53995_4549_1_1390) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3582 p C f (ec53995_4549_1_3342 p C f)

private theorem ec53995_4549_1_3925 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2072 ec53995_4549_1_2259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2072 ec53995_4549_1_2259 Bool.false Bool.false (ec53995_4549_1_3912 p C f)

private theorem ec53995_4549_1_3930 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2484 p C f) (ec53995_4549_1_877 p) ec53995_4549_1_1351 → @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1781 ec53995_4549_1_1351) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2498 p C f (ec53995_4549_1_803 p) (ec53995_4549_1_877 p) ec53995_4549_1_1781 ec53995_4549_1_1351 (ec53995_4549_1_3921 p C f)

private theorem ec53995_4549_1_3942 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1907 ec53995_4549_1_1459) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3713 p C f (ec53995_4549_1_3240 p C f)

private theorem ec53995_4549_1_3945 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1907 ec53995_4549_1_1459) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3942 p C f ec53995_4549_1_437

private theorem ec53995_4549_1_3951 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1933 ec53995_4549_1_1968) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3707 p C f (ec53995_4549_1_3259 p C f)

private theorem ec53995_4549_1_3953 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 126719)) ec53995_4549_1_2061) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_2061 Bool.false (nat_lit 126719) (ec53995_4549_1_3945 p C f)

private theorem ec53995_4549_1_3965 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2068 ec53995_4549_1_2165) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2068 ec53995_4549_1_2165 Bool.false Bool.false (ec53995_4549_1_3953 p C f)

private theorem ec53995_4549_1_3968 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_953 p) (ec53995_4549_1_1009 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1134 ec53995_4549_1_1286) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3628 p C f (ec53995_4549_1_3491 p C f)

private theorem ec53995_4549_1_3969 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1134 ec53995_4549_1_1286) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3968 p C f (ec53995_4549_1_1733 p)

private theorem ec53995_4549_1_3984 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_1714) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1714 Bool.false (nat_lit 1279) (ec53995_4549_1_3969 p C f)

private theorem ec53995_4549_1_3990 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1220 ec53995_4549_1_1292) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3626 p C f (ec53995_4549_1_3561 p C f)

private theorem ec53995_4549_1_3991 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1220 ec53995_4549_1_1292) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3990 p C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec53995_4549_1_3992 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_1856 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1737 ec53995_4549_1_1856) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1737 ec53995_4549_1_1856 Bool.false Bool.false (ec53995_4549_1_3984 p C f)

private theorem ec53995_4549_1_4000 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 24988)) ec53995_4549_1_1741) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1741 Bool.true (nat_lit 24988) (ec53995_4549_1_3991 p C f)

private theorem ec53995_4549_1_4004 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1950 ec53995_4549_1_2196) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3608 p C f (ec53995_4549_1_3618 p C f)

private theorem ec53995_4549_1_4006 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2098 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1762 ec53995_4549_1_2098) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1762 ec53995_4549_1_2098 Bool.true Bool.false (ec53995_4549_1_4000 p C f)

private theorem ec53995_4549_1_4007 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1508 ec53995_4549_1_1974) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3637 p C f (ec53995_4549_1_3613 p C f)

private theorem ec53995_4549_1_4012 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2255 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2318 ec53995_4549_1_2255) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2318 ec53995_4549_1_2255 Bool.false Bool.false (ec53995_4549_1_4004 p C f)

private theorem ec53995_4549_1_4014 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_2109) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_2109 Bool.false (nat_lit 1279) (ec53995_4549_1_4007 p C f)

private theorem ec53995_4549_1_4029 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_633 p) (ec53995_4549_1_439 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1447 ec53995_4549_1_1832) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3301 p C f (ec53995_4549_1_3847 p C f)

private theorem ec53995_4549_1_4038 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1447 ec53995_4549_1_1832) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4029 p C f (ec53995_4549_1_2510 p)

private theorem ec53995_4549_1_4040 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_1009 p) (ec53995_4549_1_826 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1304 ec53995_4549_1_1866) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3528 p C f (ec53995_4549_1_3768 p C f)

private theorem ec53995_4549_1_4046 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_2022) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_2022 Bool.false (nat_lit 1279) (ec53995_4549_1_4038 p C f)

private theorem ec53995_4549_1_4057 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1603 ec53995_4549_1_1127) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_3719 p C f (ec53995_4549_1_3672 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4066 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_1875) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1875 Bool.false (nat_lit 1279) (ec53995_4549_1_4057 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4069 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1304 ec53995_4549_1_1866) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4040 p C f (ec53995_4549_1_2610 p)

private theorem ec53995_4549_1_4071 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_1276 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1883 ec53995_4549_1_1276) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1883 ec53995_4549_1_1276 Bool.false Bool.true (ec53995_4549_1_4066 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4072 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_2012) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_2012 Bool.false (nat_lit 1279) (ec53995_4549_1_4069 p C f)

private theorem ec53995_4549_1_4076 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2113 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2026 ec53995_4549_1_2113) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2026 ec53995_4549_1_2113 Bool.false Bool.false (ec53995_4549_1_4072 p C f)

private theorem ec53995_4549_1_4078 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 26190484) ec53995_4549_1_1096 (Nat.add (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) (Nat.mul (Nat.succ n) (Nat.add ec53995_4549_1_1358 ec53995_4549_1_1836)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1586 p C f) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3892 p C f (ec53995_4549_1_3388 p C f)

private theorem ec53995_4549_1_4081 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 26190484) ec53995_4549_1_1096 (Nat.add (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) (Nat.mul (Nat.succ (nat_lit 1279)) (Nat.add ec53995_4549_1_1358 ec53995_4549_1_1836)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1586 p C f) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4078 p C f (nat_lit 1279)

private theorem ec53995_4549_1_4083 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26190484) ec53995_4549_1_1096 (ec53995_4549_1_2473 p C f)) (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) Bool.true → @LT.lt Real Real.instLT (ec53995_4549_1_1586 p C f) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4081 p C f ((by decide +kernel))

private theorem ec53995_4549_1_4085 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1949 ec53995_4549_1_1860) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3657 p C f (ec53995_4549_1_3826 p C f)

private theorem ec53995_4549_1_4090 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1882 ec53995_4549_1_1923) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3861 p C f (ec53995_4549_1_3659 p C f)

private theorem ec53995_4549_1_4094 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1781 ec53995_4549_1_1351) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3930 p C f (ec53995_4549_1_3389 p C f)

private theorem ec53995_4549_1_4096 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2328 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2150 ec53995_4549_1_2328) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2150 ec53995_4549_1_2328 Bool.false Bool.false (ec53995_4549_1_4090 p C f)

private theorem ec53995_4549_1_4099 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1781 ec53995_4549_1_1351) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4094 p C f (ec53995_4549_1_2581 p)

private theorem ec53995_4549_1_4102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec53995_4549_1_1983) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2492 p C f ec53995_4549_1_1983 Bool.false (nat_lit 1279) (ec53995_4549_1_4099 p C f)

private theorem ec53995_4549_1_4110 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2034 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1991 ec53995_4549_1_2034) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_1991 ec53995_4549_1_2034 Bool.false Bool.false (ec53995_4549_1_4102 p C f)

private theorem ec53995_4549_1_4154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1883 ec53995_4549_1_1276) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_4071 p C ec_h0 ec_h1 t f hf (ec53995_4549_1_3647 p C f)

private theorem ec53995_4549_1_4158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2195 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2029 ec53995_4549_1_2195) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2029 ec53995_4549_1_2195 Bool.true Bool.true (ec53995_4549_1_4154 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1737 ec53995_4549_1_1856) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3992 p C f (ec53995_4549_1_3865 p C f)

private theorem ec53995_4549_1_4167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2068 ec53995_4549_1_2165) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3965 p C f (ec53995_4549_1_3951 p C f)

private theorem ec53995_4549_1_4175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1877 ec53995_4549_1_2151) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3835 p C f (ec53995_4549_1_4085 p C f)

private theorem ec53995_4549_1_4186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2026 ec53995_4549_1_2113) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4076 p C f (ec53995_4549_1_4014 p C f)

private theorem ec53995_4549_1_4198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1991 ec53995_4549_1_2034) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4110 p C f (ec53995_4549_1_4046 p C f)

private theorem ec53995_4549_1_4201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1993 ec53995_4549_1_2204) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3026 p C f (ec53995_4549_1_4198 p C f)

private theorem ec53995_4549_1_4202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2384 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2336 ec53995_4549_1_2384) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2336 ec53995_4549_1_2384 Bool.false Bool.false (ec53995_4549_1_4201 p C f)

private theorem ec53995_4549_1_4204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_1762 ec53995_4549_1_2098) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4006 p C f (ec53995_4549_1_4159 p C f)

private theorem ec53995_4549_1_4208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2318 ec53995_4549_1_2255) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4012 p C f (ec53995_4549_1_4175 p C f)

private theorem ec53995_4549_1_4210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2072 ec53995_4549_1_2259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3925 p C f (ec53995_4549_1_4186 p C f)

private theorem ec53995_4549_1_4213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2150 ec53995_4549_1_2328) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4096 p C f (ec53995_4549_1_4167 p C f)

private theorem ec53995_4549_1_4217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2522 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2413 ec53995_4549_1_2522) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2413 ec53995_4549_1_2522 Bool.false Bool.false (ec53995_4549_1_4213 p C f)

private theorem ec53995_4549_1_4279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2029 ec53995_4549_1_2195) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_4158 p C ec_h0 ec_h1 t f hf (ec53995_4549_1_4204 p C f)

private theorem ec53995_4549_1_4280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2434 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2332 ec53995_4549_1_2434) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2332 ec53995_4549_1_2434 Bool.true Bool.false (ec53995_4549_1_4279 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2336 ec53995_4549_1_2384) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4202 p C f (ec53995_4549_1_4210 p C f)

private theorem ec53995_4549_1_4303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2332 ec53995_4549_1_2434) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_4280 p C ec_h0 ec_h1 t f hf (ec53995_4549_1_4208 p C f)

private theorem ec53995_4549_1_4304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) ec53995_4549_1_2587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_2503 p C f ec53995_4549_1_2544 ec53995_4549_1_2587 Bool.true Bool.false (ec53995_4549_1_4303 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2413 ec53995_4549_1_2522) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_4217 p C f (ec53995_4549_1_4289 p C f)

private theorem ec53995_4549_1_4326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2484 p C f) (Nat.add ec53995_4549_1_2544 ec53995_4549_1_2587) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_4304 p C ec_h0 ec_h1 t f hf (ec53995_4549_1_4307 p C f)

private theorem ec53995_4549_1_4328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → @LT.lt Real Real.instLT (ec53995_4549_1_1586 p C f) (ec53995_4549_1_877 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_4083 p C f (ec53995_4549_1_4326 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → ec53995_4549_1_845 p (ec53995_4549_1_1416 p C f) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_2592 p C f (ec53995_4549_1_4328 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → @LT.lt Real Real.instLT (ec53995_4549_1_1416 p C f) (ec53995_4549_1_838 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_1677 p C f (ec53995_4549_1_4330 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1183 ec53995_4549_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_3910 p η C f (ec53995_4549_1_4332 p C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.mul (Nat.succ (nat_lit 624)) ec53995_4549_1_1806) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_2570 p η C f ec53995_4549_1_1806 Bool.true (nat_lit 624) (ec53995_4549_1_4334 p η C ec_h0 ec_h1 t f hf)

private theorem ec53995_4549_1_4338_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) ec53995_4549_1_2145 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2559 p η C f) (Nat.add ec53995_4549_1_1822 ec53995_4549_1_2145) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_2571 p η C f ec53995_4549_1_1822 ec53995_4549_1_2145 Bool.true Bool.true (ec53995_4549_1_4336 p η C ec_h0 ec_h1 t f hf)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4338_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4338_q846_oai
