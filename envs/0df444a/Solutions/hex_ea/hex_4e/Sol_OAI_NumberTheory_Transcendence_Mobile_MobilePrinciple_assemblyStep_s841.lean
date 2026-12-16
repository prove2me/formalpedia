-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:08:02.805483+00:00
-- url     : https://prove2.me/submissions/1a81e650-b144-4819-8394-7eeb92347e9e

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
import Definitions.hex_65.hex_3c.Def_OAIQ841OZ019
import Definitions.hex_bc.hex_35.Def_OAIQ841OZ024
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
import Theorems.hex_56.hex_16.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_Approx_symm_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_d7.hex_aa.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_gas_le_s841
import Theorems.hex_a8.hex_fd.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ideal_bound_s841
import Theorems.hex_21.hex_a7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ideal_obstruction_s841
import Theorems.hex_61.hex_5e.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_obstruction_s841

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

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

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = k ⋆ₗ K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

end Scale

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

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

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

theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h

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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

namespace Game
variable {L cost L' cost' : ℝ} (G : Game L cost) {p q : Ports} {t t' r r' d : ℝ}

variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {M X : Gate p K}

section
variable {G}

theorem defeated.mono (h : G.defeated t' r' M) (ht : t ≤ t') (hr : r ≤ r') :
    G.defeated t r M :=
  G.mono ht hr h

theorem defeated.add_rank (h : G.defeated t r' M) (hx : LowRank d X) (hr : r + d ≤ r') :
    G.defeated t r (M + X) :=
  G.add_rank (h.mono le_rfl hr) hx

end

open MvPolynomial

end Game

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiler interface

A version of the polynomial good and terminal operations, for the
single-gate version of the sensor principle. Criteria involve ordinary
finite samples: separation is measured by an interpolation bound;
packing by a plane covering bound. No regularity assumption on the
samples (in particular, no terminal packing grids) is needed.

Use `Strategy` like a `Game`; it suffices that terminal and good
witnesses appear in any state/memory dimensions. To absorb low-rank
corrections: see `Game.defeated.near`. Terminal witnesses themselves
allow no error; to pay for tiny perturbations one may of course
propagate them back to the stopping node that charges precision.

Additional API for `Game`, with transparent `lost` (input is just a
matrix; ports inferred).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Tensor.Sensor.Game

variable {l cost t r : ℝ} {G : Game l cost}
  {A W C B A' W' C' B' : Type}
  [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  {K : Type} [Field K] [CharZero K]
  {M : Matrix (C × B) (A × W) K}

namespace lost

theorem mono (h : G.lost t r M) {t' r' : ℝ} (ht : t' ≤ t) (hr : r' ≤ r) :
    G.lost t' r' M :=
  defeated.mono h ht hr

theorem add_rank (h : G.lost t r M) {r' d : ℝ} {X : Matrix (C × B) (A × W) K}
    (hx : LowRank d X) (hr : r' + d ≤ r) :
    G.lost t r' (M + X) :=
  defeated.add_rank h hx hr

end lost
end Tensor.Sensor.Game

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))

theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)

theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h

end LowRank
end rank

section near

variable [NormedField K] [Fintype n]

namespace Near

@[symm]
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩

theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f

theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Chain
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composable chains of rectangular matrices, first acts first

`msteps A n` is `A (n-1) * ... * A 0`; the intermediate dimensions may vary.
See `Near.msteps` for approximation given size and precision budgets.

For the useful special case of square matrices we also give versions
for the product of a mapped list (first acts last).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

section list

variable {K : Type*}

variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}

variable [NormedField K]

theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]

theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]

end list

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of coordinates

`Coord m n K` is a change of coordinates (mutually inverse pair of
matrices), from `n` to `m`. For `G : Coord m n K`, `H : Coord p q K`,
`G.change H` takes a matrix from `q` to `n` and returns a matrix from
`p` to `m`.

* Composition: `Coord.comp_change`, `Coord.change_mul`.
* Constructors: `Coord.of` (check inverse with any decidable equalities),
  `perm`, `refl`, `map`, `diagonal`, `kronecker`, `blockDiagonal`, ...
* Estimates `Near.change`, `Coord.Small.comp`, ...
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

open scoped Kronecker

variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

variable {a b c d : ℝ}

variable [NormedField K]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)


end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_KroneckerRank
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers_1 _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rank of a Kronecker product

In tensor product bases the image of a Kronecker product is the tensor
product of the images. Over a field, the natural inclusion of this tensor
product into the ambient space is injective.
-/

section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open scoped Kronecker

/-- Matrix rank is multiplicative for Kronecker products over every field. -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Tensor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor products of approximations

* Exact rank multiplicativity.
* First-order estimates via telescoping. For both binary and finite tensor
  products, relative rank costs (normed by width) add. In the presence of
  small unrestricted-rank errors, require size bounds on one side only.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)
open scoped Kronecker

variable {K : Type*}

section binary

variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}

theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

namespace LowRank

variable [Field K]

theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg

end LowRank

namespace Near

variable [NormedField K]

theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩

theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)

end Near
end binary

/-! ## Supplement: lossless ultrametric estimates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

section Blocks

lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a

lemma copied_kron [DecidableEq S] (A : Matrix (I × V) (I × U) K) :
    copied A =
      ((1 : Matrix S S K) ⊗ₖ A).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  ext; simp [copied, Matrix.one_apply, ite_mul]

variable [DecidableEq S]

lemma near_copied [Fintype S] [Fintype I] [Fintype U] [Fintype V]
    {A B : Matrix (I × V) (I × U) K}
    (h : Near a b A B) : Near (Fintype.card S * a) b (copied (S := S) A) (copied B) := by
  rw [copied_kron, copied_kron, ← zero_add b]
  exact (h.kronecker_left MatSmall.one).submatrix _ _

lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z

lemma small_sub_routed (p : Equiv.Perm S) {A B : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i - B i)) : MatSmall a (routed p A - routed p B) := by
  convert small_routed p h using 1
  all_goals try with_reducible_and_instances rfl
  ext i j; by_cases h : i.1 = p j.1 <;> simp [routed, h]

end Blocks

/-! ## Size -/

/-! ## Perturbations -/

namespace Machine

variable {r p r' p' : ℝ}

lemma Approx.trans (h : Approx r p m m') {m''} (h' : Approx r' p' m' m'')
    {r'' p''} (hr : r + r' ≤ r'') (hp : p'' + 1 ≤ p) (hp' : p'' + 1 ≤ p') :
    Approx r'' p'' m m'' :=
  fun i => ((h i).trans (h' i)).mono hr (by
    rw [← max_add_add_right]; apply max_le <;> linarith)

end Machine

lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity

lemma dust_eq (e : Layout) :
    e.dust = Fintype.card e.Slot * (e.moveRank e.B e.J) := by
  rw [dust, Config.moveRank]
  change _ = _ * (_ * (Fintype.card (e.J × e.MonIdx) : ℝ))
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

namespace Machine
variable {p : ℝ}

lemma approx_of_shift
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hs : ∀ s v, MatSmall (-p) (shiftMat (signed v (m.η s)) - shiftMat (signed v (m'.η s)))) :
    Approx e.dust p m m' := by
  cases m; cases m'
  dsimp only at hl hh hr hc
  subst_vars
  intro o
  cases o with
  | step =>
    rw [op, op, dust_eq]
    exact near_copied (hm _ _)
  | write => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | scan => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | pulse =>
    rw [op, op]
    refine (small_sub_routed _ ?_).near.mono e.dust_nonneg le_rfl
    exact fun _ => hs _ _

lemma approx_move
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl) (he : m.η = m'.η)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i)) :
    Approx e.dust p m m' :=
  approx_of_shift hl hh hr hc hm fun s v => by rw [he, sub_self]; exact MatSmall.zero

end Machine

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Ideal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal execution

In this file we execute the entire mobile recipe on the nose with
ideal path transportation. Read speeds are dialed by an inverse to
the system of transported readers. We work sector-by-sector with
correct guesses, using play of evaluation vectors. The result is
in the format needed to give demonstrations in the compiler, up
to endpoint projections for degree purposes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)

variable {e : Layout}

namespace Paths
variable {w : e.WorldData} (f : Paths w)

lemma exists_simulated (hw : w.Valid) {u} (h : w.GoodAt u) :
    ∃ f : Paths w, f.Simulated u := by
  obtain ⟨T, p, bt, ⟨L, bl, hl⟩, ht, ho, hr⟩ := h
  refine ⟨⟨T, p, L, bt, bl, hl, ht, hw⟩, ?_⟩
  rintro (_ | _) a
  · exact ho a
  · exact hr a

end Paths

/-! ## Mixing and masking samples

We may use only a subset of samples as the output of an amplification step.
It is convenient to zero the columns outside that subset.
-/

lemma mul_mask (A : e.FullMat ℂ) (T : Finset e.SampleIdx) (i j) :
    (A * mask T) i j = if j.1.1.tag ∈ T then A i j else 0 := by
  simp [mask, mul_ite]

lemma mask_univ : mask (Finset.univ : Finset e.SampleIdx) = 1 := by
  ext; simp [mask, diagonal_apply, Matrix.one_apply]

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

variable (R : Type) [CommRing R]

variable {e R}

lemma formatted_add (A B : e.FullMat R) :
    formatted (A+B) = formatted A + formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl

variable {K : Type} {r a : ℝ}

lemma formatted_rank [Field K] {A : e.FullMat K}
    (h : LowRank r A) : LowRank r (formatted A) :=
  (((h.mul_left _).mul_right _).transpose.submatrix _ _)

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

section

variable [Field K] [CharZero K] {G : Strategy e.setup} {t : ℝ} {A : e.FullMat K}

lemma Down.mono (h : Down G t r A) {t' r'} (ht : t' ≤ t) (hr : r' ≤ r) : Down G t' r' A :=
  Game.lost.mono h ht hr

lemma Down.add_rank (h : Down G t r A) {X d r'} (hx : LowRank d X) (hr : r' + d ≤ r) :
    Down G t r' (A + X) := by
  rw [Down, formatted_add]
  exact Game.lost.add_rank h (formatted_rank hx) hr

end

variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}

lemma Down.close (h : Down G t r A) (p) : CloseDown G t r p A :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩

lemma Down.near (h : Down G t r A) {d r'} (hn : Near d (-p) A B) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hca⟩ := hn.symm.corrected
  exact ⟨C, by simpa using h.add_rank hca hr, hc⟩

lemma CloseDown.near (h : CloseDown G t r p A) {d q r' p'}
    (hn : Near d (-q) A B) (hr : r' + d ≤ r)
    (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    CloseDown G t r' p' B := by
  obtain ⟨_,hc,ha⟩ := h
  exact hc.near ((ha.near.symm.trans hn).mono (zero_add _).le
    (by rw [← le_sub_iff_add_le, max_le_iff]; constructor <;> linarith)) hr

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Trail
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

lemma gas_nonneg (ha : 0 ≤ a) : 0 ≤ e.gas a := by
  have : 0 ≤ e.bits := Real.log_natCast_nonneg _
  unfold gas
  positivity

lemma near_full {ops : e.Inst → e.FullMat K}
    (hm : m.OpBound a) (ha : 0 ≤ a)
    (hn : ∀ i, Near r (-p) (m.op i) (ops i))
    (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near (e.recipe.length*r) (-p') m.full (e.recipe.map ops).prod := by
  have hp₀ : 0 ≤ p := le_trans (add_nonneg hpr (gas_nonneg ha)) hp
  refine (Near.list_prod hp₀ (fun i _ => (hn i).mono le_rfl (by linarith))
    (fun i _ => hm i)).mono le_rfl ?_
  change e.gas a - p ≤ _
  linarith

lemma Machine.Approx.full (h : Approx r p m m') (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : e.recipe.length*r ≤ r') (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near r' (-p') m.full m'.full :=
  (near_full hm ha h hpr hp).mono hr le_rfl

variable [CharZero K]

/-! ## Whole gate operations -/

lemma near_mask {A B : e.FullMat ℂ} (h : Near r a A B) (T) :
    Near r a (A * mask T) (B * mask T) := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨_, hx.mul_right (mask T), ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.sub_mul]
  intro i j
  rw [mul_mask]
  split
  · exact he _ _
  · exact small_z

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

namespace Tray

variable (v : e.Tray)

lemma approx_ideal {f : Paths w} (hf : f.Simulated u) (M) :
    Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) (v.ideal f M) :=
  Machine.approx_move rfl rfl rfl rfl rfl hf

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_pos : 0 < e.ℓ := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (@And.right (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@And.right (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) h)))) ((by decide +kernel))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_pos : 0 < e.quota := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))).1 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) h))))))) ((by decide +kernel))))

/-! ## Rank losses -/

omit [Big e] in
lemma chip_nonneg : 0 ≤ e.chip :=
  mul_nonneg (by positivity) e.dust_nonneg

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9642_1_3 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec99905_9642_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9642_1_3 e ec_h0).2

private theorem ec99905_9642_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9642_1_6 e ec_h0).1

private theorem ec99905_9642_1_24 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_12 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9642_1_12 e) ec99905_9642_1_10)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9642_1_12 e) ec99905_9642_1_10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9642_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_12 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_12 e) → @LE.le Real Real.instLE (ec99905_9642_1_12 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9642_1_12 e) ec99905_9642_1_10) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_9642_1_12 e) ec99905_9642_1_10 ((by decide +kernel))).2

private theorem ec99905_9642_1_29 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9642_1_26)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9642_1_26)) ec99905_9642_1_26) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_9642_1_26

private theorem ec99905_9642_1_35 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9642_1_32 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9642_1_32 e))) (ec99905_9642_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_9642_1_32 e)

private theorem ec99905_9642_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9642_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9642_1_35 e).1

private theorem ec99905_9642_1_47 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LT.lt Real Real.instLT (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LE.le Real Real.instLE (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LE.le Real Real.instLE (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LE.le Real Real.instLE (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_33 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_5 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_33 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_5 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)

private theorem ec99905_9642_1_100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9642_1_47 e).1 ((ec99905_9642_1_24 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9642_1_38 e) (ec99905_9642_1_12 e) (ec99905_9642_1_39 e) (ec99905_9642_1_7 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9642_1_13 (ec99905_9642_1_5 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_9642_1_6 e ec_h0).2)

private theorem ec99905_9642_1_114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_34 (ec99905_9642_1_112 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9642_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9642_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_30 (ec99905_9642_1_110 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e) (ec99905_9642_1_115 e)

private theorem ec99905_9642_1_127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_27 (ec99905_9642_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e) (ec99905_9642_1_126 e)

private theorem ec99905_9642_1_128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_25 (ec99905_9642_1_105 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e) (ec99905_9642_1_127 e)

private theorem ec99905_9642_1_129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_23 (ec99905_9642_1_104 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e) (ec99905_9642_1_128 e)

private theorem ec99905_9642_1_130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_22 (ec99905_9642_1_101 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e) (ec99905_9642_1_129 e)

private theorem ec99905_9642_1_131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_20 (ec99905_9642_1_96 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e) (ec99905_9642_1_130 e)

private theorem ec99905_9642_1_132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_19 (ec99905_9642_1_93 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e) (ec99905_9642_1_131 e)

private theorem ec99905_9642_1_133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_15 (ec99905_9642_1_77 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e) (ec99905_9642_1_132 e)

private theorem ec99905_9642_1_134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_9 (ec99905_9642_1_72 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e) (ec99905_9642_1_133 e)

private theorem ec99905_9642_1_135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)) ec99905_9642_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9642_1_34 ec99905_9642_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_118 e ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e) (ec99905_9642_1_134 e)

private theorem ec99905_9642_1_136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_1 (ec99905_9642_1_53 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e) (ec99905_9642_1_134 e)

private theorem ec99905_9642_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ (nat_lit 196607999)) ec99905_9642_1_81) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_124 e ec99905_9642_1_81 Bool.false (nat_lit 196607999) (ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9642_1_13) ec99905_9642_1_26 ec99905_9642_1_50 ec99905_9642_1_69 (ec99905_9642_1_122 e ec99905_9642_1_13 ec99905_9642_1_46 (nat_lit 100) (ec99905_9642_1_117 e ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e) (ec99905_9642_1_134 e))) (ec99905_9642_1_118 e ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e) (ec99905_9642_1_128 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_9642_1_26 ec99905_9642_1_13 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))))

private theorem ec99905_9642_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9642_1_42 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9642_1_17 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_62 ec99905_9642_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9642_1_17 e)) (ec99905_9642_1_42 e) ec99905_9642_1_62 ec99905_9642_1_54 (ec99905_9642_1_122 e (ec99905_9642_1_17 e) ec99905_9642_1_59 (nat_lit 1000) (ec99905_9642_1_117 e ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e) (ec99905_9642_1_131 e))) (ec99905_9642_1_118 e ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e) (ec99905_9642_1_132 e))

private theorem ec99905_9642_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_62 ec99905_9642_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_138 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_9642_1_14 e) ec99905_9642_1_11 ((by decide +kernel))).2.2.1

private theorem ec99905_9642_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ (nat_lit 196607)) ec99905_9642_1_80) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_124 e ec99905_9642_1_80 Bool.false (nat_lit 196607) (ec99905_9642_1_139 e)

private theorem ec99905_9642_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9642_1_43 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_9642_1_18 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_67 ec99905_9642_1_40) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_9642_1_18 e)) (ec99905_9642_1_43 e) ec99905_9642_1_67 ec99905_9642_1_40 (ec99905_9642_1_122 e (ec99905_9642_1_18 e) ec99905_9642_1_61 (nat_lit 3) (ec99905_9642_1_117 e ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e) (ec99905_9642_1_130 e))) (ec99905_9642_1_118 e (nat_lit 1) (ec99905_9642_1_43 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81003282480)) (ec99905_9642_1_136 e))

private theorem ec99905_9642_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_67 ec99905_9642_1_40) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_141 e (ec99905_9642_1_24 e).2.1

private theorem ec99905_9642_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_102 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_82 ec99905_9642_1_102) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_82 ec99905_9642_1_102 Bool.false Bool.false (ec99905_9642_1_140 e)

private theorem ec99905_9642_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_86 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_79 ec99905_9642_1_86) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_79 ec99905_9642_1_86 Bool.false Bool.false (ec99905_9642_1_142 e)

private theorem ec99905_9642_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e))) (Nat.add ec99905_9642_1_41 ec99905_9642_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_9642_1_116 e) (ec99905_9642_1_43 e) (ec99905_9642_1_8 e) ec99905_9642_1_41 ec99905_9642_1_52 (ec99905_9642_1_117 e (nat_lit 1) (ec99905_9642_1_43 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81003282480)) (ec99905_9642_1_136 e)) (ec99905_9642_1_117 e ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e) (ec99905_9642_1_133 e))

private theorem ec99905_9642_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (ec99905_9642_1_63 e) ec99905_9642_1_75 → @Eq Real (ec99905_9642_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_78 ec99905_9642_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e)) (ec99905_9642_1_63 e) ec99905_9642_1_78 ec99905_9642_1_75 (ec99905_9642_1_145 e)

private theorem ec99905_9642_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9642_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_78 ec99905_9642_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_146 e (ec99905_9642_1_118 e ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e) (ec99905_9642_1_115 e))

private theorem ec99905_9642_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_78 ec99905_9642_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_147 e ((ec99905_9642_1_47 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_9642_1_100 e ec_h0))

private theorem ec99905_9642_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9642_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_32 e) ec99905_9642_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_58 ec99905_9642_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_120 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9642_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_32 e) ec99905_9642_1_16) ec99905_9642_1_58 ec99905_9642_1_85 (ec99905_9642_1_122 e (ec99905_9642_1_42 e) ec99905_9642_1_55 (nat_lit 65536) (ec99905_9642_1_117 e ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e) (ec99905_9642_1_132 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_9642_1_116 e) (ec99905_9642_1_32 e) ec99905_9642_1_16 ec99905_9642_1_74 ec99905_9642_1_48 (ec99905_9642_1_118 e ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e) (ec99905_9642_1_126 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_9642_1_116 e) ec99905_9642_1_13 ec99905_9642_1_45 (nat_lit 1048576) (ec99905_9642_1_135 e)))

private theorem ec99905_9642_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_58 ec99905_9642_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_149 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_9642_1_32 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_9642_1_14 e) ec99905_9642_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec99905_9642_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_9642_1_97) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_124 e ec99905_9642_1_97 Bool.true (nat_lit 2) (ec99905_9642_1_150 e)

private theorem ec99905_9642_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_95 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_99 ec99905_9642_1_95) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_99 ec99905_9642_1_95 Bool.true Bool.false (ec99905_9642_1_151 e)

private theorem ec99905_9642_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_94 ec99905_9642_1_84) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_94 ec99905_9642_1_84 Bool.false Bool.false (ec99905_9642_1_124 e ec99905_9642_1_92 Bool.false (nat_lit 2) (ec99905_9642_1_121 e (ec99905_9642_1_32 e) (ec99905_9642_1_44 e) ec99905_9642_1_73 ec99905_9642_1_70 (ec99905_9642_1_117 e ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e) (ec99905_9642_1_126 e)) (ec99905_9642_1_118 e ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e) (ec99905_9642_1_127 e)) (ec99905_9642_1_35 e).2)) (ec99905_9642_1_137 e)

private theorem ec99905_9642_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_79 ec99905_9642_1_86) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_144 e (ec99905_9642_1_124 e ec99905_9642_1_83 Bool.false (nat_lit 196607999) (ec99905_9642_1_119 e ec99905_9642_1_31 (ec99905_9642_1_17 e) ec99905_9642_1_66 ec99905_9642_1_57 (ec99905_9642_1_117 e ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e) (ec99905_9642_1_129 e)) (ec99905_9642_1_118 e ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e) (ec99905_9642_1_131 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_9642_1_28 (ec99905_9642_1_14 e) (ec99905_9642_1_3 e ec_h0).1 ec99905_9642_1_29.1)))

private theorem ec99905_9642_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_90 ec99905_9642_1_103) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_90 ec99905_9642_1_103 Bool.false Bool.false (ec99905_9642_1_124 e ec99905_9642_1_88 Bool.false (nat_lit 196607999) (ec99905_9642_1_121 e ec99905_9642_1_26 ec99905_9642_1_31 ec99905_9642_1_68 ec99905_9642_1_65 (ec99905_9642_1_117 e ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e) (ec99905_9642_1_128 e)) (ec99905_9642_1_118 e ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e) (ec99905_9642_1_129 e)) ec99905_9642_1_29.2)) (ec99905_9642_1_153 e)

private theorem ec99905_9642_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_99 ec99905_9642_1_95) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_152 e (ec99905_9642_1_148 e ec_h0)

private theorem ec99905_9642_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_82 ec99905_9642_1_102) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_143 e (ec99905_9642_1_154 e ec_h0)

private theorem ec99905_9642_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_106 ec99905_9642_1_111) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_123 e ec99905_9642_1_106 ec99905_9642_1_111 Bool.false Bool.true (ec99905_9642_1_157 e ec_h0)

private theorem ec99905_9642_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_91 ec99905_9642_1_107) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_123 e ec99905_9642_1_91 ec99905_9642_1_107 Bool.false Bool.true (ec99905_9642_1_124 e ec99905_9642_1_89 Bool.false (nat_lit 2) (ec99905_9642_1_119 e (ec99905_9642_1_44 e) (ec99905_9642_1_18 e) ec99905_9642_1_71 ec99905_9642_1_64 (ec99905_9642_1_117 e ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e) (ec99905_9642_1_127 e)) (ec99905_9642_1_118 e ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e) (ec99905_9642_1_130 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_9642_1_38 e) (ec99905_9642_1_12 e) (ec99905_9642_1_7 e ec_h0) (ec99905_9642_1_39 e)))) (ec99905_9642_1_156 e ec_h0)

private theorem ec99905_9642_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_106 ec99905_9642_1_111) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_158 e ec_h0 (ec99905_9642_1_159 e ec_h0)

private theorem ec99905_9642_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9642_1_5 e) (ec99905_9642_1_60 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9642_1_5 e) (ec99905_9642_1_60 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (Nat.add ec99905_9642_1_113 ec99905_9642_1_125) (ec99905_9642_1_123 e ec99905_9642_1_113 ec99905_9642_1_125 Bool.true Bool.true (ec99905_9642_1_123 e ec99905_9642_1_98 ec99905_9642_1_108 Bool.true Bool.false (ec99905_9642_1_123 e ec99905_9642_1_87 ec99905_9642_1_56 Bool.true Bool.true (ec99905_9642_1_120 e (ec99905_9642_1_63 e) (ec99905_9642_1_8 e) ec99905_9642_1_76 ec99905_9642_1_49 (ec99905_9642_1_117 e ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e) (ec99905_9642_1_115 e)) (ec99905_9642_1_118 e ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e) (ec99905_9642_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_9642_1_60 e) (ec99905_9642_1_5 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_9642_1_5 e) (ec99905_9642_1_60 e) h) (ec99905_9642_1_100 e ec_h0))) (ec99905_9642_1_124 e ec99905_9642_1_51 Bool.true (nat_lit 19657654271) (ec99905_9642_1_120 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9642_1_13 (nat_lit 0) ec99905_9642_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_9642_1_116 e)) (ec99905_9642_1_135 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec99905_9642_1_155 e)) (ec99905_9642_1_160 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_le_cap : e.ℓ ≤ e.cap := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_9642_1_5 e) (ec99905_9642_1_60 e)) (ec99905_9642_1_161 e ec_h0)))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {f : Paths w} {M : Matrix e.B e.B ℂ} {v : e.Tray} {T : Finset e.SampleIdx}
  {X : e.Points}

private theorem ec12990_2713_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec12990_2713_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_14 e ec_h0).2

private theorem ec12990_2713_1_26 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_23 e ec_h0).1

private theorem ec12990_2713_1_27 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_23 e ec_h0).2

private theorem ec12990_2713_1_70 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_2713_1_49 e)

private theorem ec12990_2713_1_79 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

private theorem ec12990_2713_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_20 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (ec12990_2713_1_20 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec12990_2713_1_27 e ec_h0)

private theorem ec12990_2713_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_70 e ec12990_2713_1_35 ((by decide +kernel))).2

private theorem ec12990_2713_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2713_1_179 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_2713_1_179 e))) (ec12990_2713_1_179 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec12990_2713_1_179 e)

private theorem ec12990_2713_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2713_1_179 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_192 e).1

private theorem ec12990_2713_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)

private theorem ec12990_2713_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_49 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_194 e) (ec12990_2713_1_49 e) (ec12990_2713_1_197 e) (ec12990_2713_1_26 e ec_h0)

private theorem ec12990_2713_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_244 e) ec12990_2713_1_177) (ec12990_2713_1_244 e) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec12990_2713_1_244 e) ec12990_2713_1_177 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec12990_2713_1_164 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 4)))

private theorem ec12990_2713_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_213 e).1 ((ec12990_2713_1_146 e).1 (ec12990_2713_1_367 e ec_h0)) (ec12990_2713_1_141 e ec_h0)

private theorem ec12990_2713_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_374 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_244 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec12990_2713_1_374 e) (ec12990_2713_1_244 e) Bool.false (nat_lit 1) (nat_lit 4) (ec12990_2713_1_433 e) ((by decide +kernel))).1 (ec12990_2713_1_504 e ec_h0)

private theorem ec12990_3722_1_1 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec12990_3722_1_11 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3722_1_1 e ec_h0).2

private theorem ec12990_3722_1_12 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3722_1_11 e ec_h0).2

private theorem ec12990_3722_1_13 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3722_1_11 e ec_h0).1

private theorem ec12990_3722_1_51 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec12990_3722_1_39 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec12990_3722_1_39 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec12990_3722_1_39

private theorem ec12990_3722_1_110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_7 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3722_1_22 (ec12990_3722_1_7 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec12990_3722_1_12 e ec_h0)

private theorem ec12990_3722_1_111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_23 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3722_1_23 e) ec12990_3722_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3722_1_23 e) ec12990_3722_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_3722_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_23 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_23 e) → @LE.le Real Real.instLE (ec12990_3722_1_23 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3722_1_23 e) ec12990_3722_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_3722_1_23 e) ec12990_3722_1_16 ((by decide +kernel))).2

private theorem ec12990_3722_1_119 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_3722_1_116)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_3722_1_116)) ec12990_3722_1_116) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec12990_3722_1_116

private theorem ec12990_3722_1_126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_3722_1_123 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_3722_1_123 e))) (ec12990_3722_1_123 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec12990_3722_1_123 e)

private theorem ec12990_3722_1_129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_3722_1_123 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3722_1_126 e).1

private theorem ec12990_3722_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LT.lt Real Real.instLT (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_121 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_7 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_121 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_7 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)

private theorem ec12990_3722_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_121 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_7 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_121 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_7 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3722_1_145 e).2.2.2.2

private theorem ec12990_3722_1_152 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec12990_3722_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec12990_3722_1_22)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec12990_3722_1_116 ec12990_3722_1_22 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec12990_3722_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) ec12990_3722_1_30 (ec12990_3722_1_169 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)

private theorem ec12990_3722_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)

private theorem ec12990_3722_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) ec12990_3722_1_27 (ec12990_3722_1_170 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)

private theorem ec12990_3722_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66650212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66650212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)

private theorem ec12990_3722_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66650212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66650212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)

private theorem ec12990_3722_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66650212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66650212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)

private theorem ec12990_3722_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)

private theorem ec12990_3722_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)

private theorem ec12990_3722_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429428010254336000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429428010254336000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_26 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)

private theorem ec12990_3722_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_175 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_175 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_3722_1_175 e)

private theorem ec12990_3722_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_175 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_175 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_3722_1_175 e)

private theorem ec12990_3722_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_3722_1_174 e)

private theorem ec12990_3722_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) ec12990_3722_1_26 (ec12990_3722_1_171 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)

private theorem ec12990_3722_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429428010254336000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429428010254336000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)

private theorem ec12990_3722_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429428010254336000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429428010254336000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_26 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)

private theorem ec12990_3722_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_3722_1_187 e)

private theorem ec12990_3722_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_187 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_187 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_3722_1_187 e)

private theorem ec12990_3722_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_3722_1_187 e)

private theorem ec12990_3722_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_187 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_187 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_3722_1_187 e)

private theorem ec12990_3722_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) ec12990_3722_1_25 (ec12990_3722_1_194 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)

private theorem ec12990_3722_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_25 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)

private theorem ec12990_3722_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)

private theorem ec12990_3722_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_25 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)

private theorem ec12990_3722_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_3722_1_196 e)

private theorem ec12990_3722_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_196 e) ec12990_3722_1_22 ec12990_3722_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_3722_1_22) (Nat.mul n ec12990_3722_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_3722_1_196 e) ec12990_3722_1_22 ec12990_3722_1_58

private theorem ec12990_3722_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)

private theorem ec12990_3722_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)

private theorem ec12990_3722_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)

private theorem ec12990_3722_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) ec12990_3722_1_28 (ec12990_3722_1_202 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)

private theorem ec12990_3722_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_3722_1_205 e)

private theorem ec12990_3722_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_3722_1_205 e)

private theorem ec12990_3722_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_205 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_3722_1_205 e)

private theorem ec12990_3722_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)

private theorem ec12990_3722_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)

private theorem ec12990_3722_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) ec12990_3722_1_59 (ec12990_3722_1_204 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)

private theorem ec12990_3722_1_217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)

private theorem ec12990_3722_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_3722_1_215 e)

private theorem ec12990_3722_1_219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_215 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_3722_1_215 e)

private theorem ec12990_3722_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_3722_1_215 e)

private theorem ec12990_3722_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_3722_1_215 e)

private theorem ec12990_3722_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) ec12990_3722_1_22 ec12990_3722_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_3722_1_22) (Nat.mul n ec12990_3722_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_210 e ec12990_3722_1_22 ec12990_3722_1_52

private theorem ec12990_3722_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) ec12990_3722_1_14 (ec12990_3722_1_161 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_180 e ec12990_3722_1_14 (ec12990_3722_1_38 e) (ec12990_3722_1_161 e) (ec12990_3722_1_176 e)

private theorem ec12990_3722_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) ec12990_3722_1_21 (ec12990_3722_1_160 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_177 e ec12990_3722_1_21 (ec12990_3722_1_36 e) (ec12990_3722_1_160 e) (ec12990_3722_1_172 e)

private theorem ec12990_3722_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) ec12990_3722_1_19 (ec12990_3722_1_128 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_188 e ec12990_3722_1_19 (ec12990_3722_1_139 e) (ec12990_3722_1_128 e) (ec12990_3722_1_186 e)

private theorem ec12990_3722_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) ec12990_3722_1_18 (ec12990_3722_1_162 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_198 e ec12990_3722_1_18 (ec12990_3722_1_123 e) (ec12990_3722_1_162 e) (ec12990_3722_1_195 e)

private theorem ec12990_3722_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) ec12990_3722_1_9 ec12990_3722_1_84 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_188 e ec12990_3722_1_9 (ec12990_3722_1_36 e) ec12990_3722_1_84 (ec12990_3722_1_225 e)

private theorem ec12990_3722_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) ec12990_3722_1_6 (ec12990_3722_1_151 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_177 e ec12990_3722_1_6 ec12990_3722_1_22 (ec12990_3722_1_151 e) (ec12990_3722_1_224 e)

private theorem ec12990_3722_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) ec12990_3722_1_3 ec12990_3722_1_68 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_180 e ec12990_3722_1_3 (ec12990_3722_1_135 e) ec12990_3722_1_68 (ec12990_3722_1_223 e)

private theorem ec12990_3722_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) ec12990_3722_1_15 (ec12990_3722_1_166 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_206 e ec12990_3722_1_15 (ec12990_3722_1_155 e) (ec12990_3722_1_166 e) (ec12990_3722_1_209 e)

private theorem ec12990_3722_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) ec12990_3722_1_29 (ec12990_3722_1_167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_214 e ec12990_3722_1_29 (ec12990_3722_1_155 e) (ec12990_3722_1_167 e) (ec12990_3722_1_216 e)

private theorem ec12990_3722_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) ec12990_3722_1_10 ec12990_3722_1_71 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_198 e ec12990_3722_1_10 (ec12990_3722_1_135 e) ec12990_3722_1_71 (ec12990_3722_1_226 e)

private theorem ec12990_3722_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)) ec12990_3722_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_26 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_189 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429428010254336000)) (ec12990_3722_1_227 e)

private theorem ec12990_3722_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) ec12990_3722_1_0 ec12990_3722_1_74 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_206 e ec12990_3722_1_0 (ec12990_3722_1_153 e) ec12990_3722_1_74 (ec12990_3722_1_230 e)

private theorem ec12990_3722_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)) ec12990_3722_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_25 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_197 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec12990_3722_1_232 e)

private theorem ec12990_3722_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) ec12990_3722_1_17 (ec12990_3722_1_159 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_214 e ec12990_3722_1_17 (ec12990_3722_1_20 e) (ec12990_3722_1_159 e) (ec12990_3722_1_231 e)

private theorem ec12990_3722_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)) ec12990_3722_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_28 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_207 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456852)) (ec12990_3722_1_234 e)

private theorem ec12990_3722_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) ec12990_3722_1_2 (ec12990_3722_1_149 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_214 e ec12990_3722_1_2 ec12990_3722_1_22 (ec12990_3722_1_149 e) (ec12990_3722_1_236 e)

private theorem ec12990_3722_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_7 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3722_1_110 e ec_h0

private theorem ec12990_3722_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3722_1_13 e ec_h0

private theorem ec12990_3722_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE ec12990_3722_1_116 (ec12990_3722_1_153 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE ec12990_3722_1_116 (ec12990_3722_1_153 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) (Nat.add ec12990_3722_1_168 ec12990_3722_1_163) (ec12990_3722_1_192 e ec12990_3722_1_168 ec12990_3722_1_163 Bool.true Bool.true (ec12990_3722_1_192 e ec12990_3722_1_136 ec12990_3722_1_147 Bool.true Bool.true (ec12990_3722_1_191 e (ec12990_3722_1_63 e) ec12990_3722_1_33 ec12990_3722_1_98 ec12990_3722_1_80 (ec12990_3722_1_193 e (ec12990_3722_1_36 e) ec12990_3722_1_79 (nat_lit 16384000) (ec12990_3722_1_182 e ec12990_3722_1_9 (ec12990_3722_1_36 e) ec12990_3722_1_84 (ec12990_3722_1_225 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_3722_1_187 e) ec12990_3722_1_22 ec12990_3722_1_60 (nat_lit 262169) (ec12990_3722_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) (Nat.add ec12990_3722_1_131 ec12990_3722_1_144) (ec12990_3722_1_63 e) ec12990_3722_1_33 (Nat.mul (nat_lit 16384000) ec12990_3722_1_91) (Nat.mul (nat_lit 262169) ec12990_3722_1_87) (ec12990_3722_1_184 e (ec12990_3722_1_36 e) ec12990_3722_1_91 (nat_lit 16384000) (ec12990_3722_1_179 e ec12990_3722_1_21 (ec12990_3722_1_36 e) (ec12990_3722_1_160 e) (ec12990_3722_1_172 e))) (ec12990_3722_1_183 e ec12990_3722_1_22 ec12990_3722_1_87 (nat_lit 262169) (ec12990_3722_1_178 e ec12990_3722_1_6 ec12990_3722_1_22 (ec12990_3722_1_151 e) (ec12990_3722_1_224 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_3722_1_175 e) ec12990_3722_1_131 ec12990_3722_1_144 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_3722_1_175 e) (ec12990_3722_1_142 e) ec12990_3722_1_33 ec12990_3722_1_75 ec12990_3722_1_99 (ec12990_3722_1_183 e (ec12990_3722_1_137 e) ec12990_3722_1_49 (nat_lit 16384) (ec12990_3722_1_178 e (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66650212)) (ec12990_3722_1_228 e))) (ec12990_3722_1_184 e ec12990_3722_1_22 ec12990_3722_1_82 (nat_lit 262169) (ec12990_3722_1_179 e ec12990_3722_1_6 ec12990_3722_1_22 (ec12990_3722_1_151 e) (ec12990_3722_1_224 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) (Nat.add ec12990_3722_1_117 ec12990_3722_1_201) (ec12990_3722_1_142 e) ec12990_3722_1_33 (Nat.mul (nat_lit 16384) ec12990_3722_1_83) (Nat.mul (nat_lit 262169) ec12990_3722_1_100) (ec12990_3722_1_219 e (ec12990_3722_1_137 e) ec12990_3722_1_83 (nat_lit 16384) (ec12990_3722_1_217 e (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1245284)) (ec12990_3722_1_238 e))) (ec12990_3722_1_221 e ec12990_3722_1_22 ec12990_3722_1_100 (nat_lit 262169) (ec12990_3722_1_213 e ec12990_3722_1_2 ec12990_3722_1_22 (ec12990_3722_1_149 e) (ec12990_3722_1_236 e))) (nat_lit 0) ((by decide +kernel)) (ec12990_3722_1_220 e ec12990_3722_1_117 ec12990_3722_1_201 Bool.false Bool.true (ec12990_3722_1_218 e ec12990_3722_1_112 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_3722_1_215 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_20 e) (nat_lit 0) ec12990_3722_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_3722_1_215 e)) (ec12990_3722_1_217 e ec12990_3722_1_17 (ec12990_3722_1_20 e) (ec12990_3722_1_159 e) (ec12990_3722_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3722_1_35 (ec12990_3722_1_20 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_3722_1_35 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_3722_1_22 (ec12990_3722_1_7 e) (ec12990_3722_1_12 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))) (ec12990_3722_1_220 e ec12990_3722_1_154 ec12990_3722_1_165 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_3722_1_215 e) (ec12990_3722_1_156 e) ec12990_3722_1_33 ec12990_3722_1_115 ec12990_3722_1_106 (ec12990_3722_1_221 e (ec12990_3722_1_155 e) ec12990_3722_1_114 (nat_lit 16384) (ec12990_3722_1_213 e ec12990_3722_1_29 (ec12990_3722_1_155 e) (ec12990_3722_1_167 e) (ec12990_3722_1_216 e))) (ec12990_3722_1_219 e ec12990_3722_1_22 ec12990_3722_1_93 (nat_lit 262169) (ec12990_3722_1_217 e ec12990_3722_1_2 ec12990_3722_1_22 (ec12990_3722_1_149 e) (ec12990_3722_1_236 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) (Nat.add ec12990_3722_1_122 ec12990_3722_1_158) (ec12990_3722_1_156 e) ec12990_3722_1_33 (Nat.mul (nat_lit 16384) ec12990_3722_1_94) (Nat.mul (nat_lit 262169) ec12990_3722_1_54) (ec12990_3722_1_210 e (ec12990_3722_1_155 e) ec12990_3722_1_94 (nat_lit 16384) (ec12990_3722_1_207 e ec12990_3722_1_15 (ec12990_3722_1_155 e) (ec12990_3722_1_166 e) (ec12990_3722_1_209 e))) (ec12990_3722_1_211 e ec12990_3722_1_22 ec12990_3722_1_54 (nat_lit 262169) (ec12990_3722_1_208 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456852)) (ec12990_3722_1_234 e))) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_3722_1_205 e) ec12990_3722_1_122 ec12990_3722_1_158 Bool.true Bool.true (ec12990_3722_1_212 e (ec12990_3722_1_153 e) ec12990_3722_1_39 ec12990_3722_1_67 ec12990_3722_1_81 (ec12990_3722_1_208 e ec12990_3722_1_0 (ec12990_3722_1_153 e) ec12990_3722_1_74 (ec12990_3722_1_230 e)) (ec12990_3722_1_222 e (nat_lit 100) (ec12990_3722_1_237 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 (ec12990_3722_1_153 e) ec12990_3722_1_116 ec12990_3722_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 ec12990_3722_1_116 (ec12990_3722_1_153 e) h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec12990_3722_1_116 ec12990_3722_1_39 ec12990_3722_1_152))) (ec12990_3722_1_212 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3722_1_155 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3722_1_153 e) ec12990_3722_1_46) ec12990_3722_1_109 ec12990_3722_1_125 (ec12990_3722_1_211 e (ec12990_3722_1_155 e) ec12990_3722_1_96 (nat_lit 65536) (ec12990_3722_1_208 e ec12990_3722_1_15 (ec12990_3722_1_155 e) (ec12990_3722_1_166 e) (ec12990_3722_1_209 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_3722_1_205 e) (ec12990_3722_1_153 e) ec12990_3722_1_46 ec12990_3722_1_66 ec12990_3722_1_86 (ec12990_3722_1_207 e ec12990_3722_1_0 (ec12990_3722_1_153 e) ec12990_3722_1_74 (ec12990_3722_1_230 e)) (ec12990_3722_1_222 e (nat_lit 1048576) (ec12990_3722_1_237 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec12990_3722_1_153 e)).2.1 ((ec12990_3722_1_150 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec12990_3722_1_23 e) ec12990_3722_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_7 e) (ec12990_3722_1_239 e ec_h0)))))))) (ec12990_3722_1_218 e ec12990_3722_1_164 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_3722_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3722_1_137 e) (ec12990_3722_1_20 e)) (ec12990_3722_1_155 e) ec12990_3722_1_141 ec12990_3722_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_3722_1_215 e) (ec12990_3722_1_137 e) (ec12990_3722_1_20 e) ec12990_3722_1_70 ec12990_3722_1_107 (ec12990_3722_1_213 e (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1245284)) (ec12990_3722_1_238 e)) (ec12990_3722_1_213 e ec12990_3722_1_17 (ec12990_3722_1_20 e) (ec12990_3722_1_159 e) (ec12990_3722_1_231 e))) (ec12990_3722_1_217 e ec12990_3722_1_29 (ec12990_3722_1_155 e) (ec12990_3722_1_167 e) (ec12990_3722_1_216 e)) ((ec12990_3722_1_150 e).2.2.2.2.2.2.1 ((ec12990_3722_1_145 e).1 ((ec12990_3722_1_111 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_127 e) (ec12990_3722_1_23 e) (ec12990_3722_1_129 e) (ec12990_3722_1_240 e ec_h0))) (ec12990_3722_1_239 e ec_h0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_3722_1_175 e) ec12990_3722_1_138 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_3722_1_175 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3722_1_36 e)) (ec12990_3722_1_137 e) ec12990_3722_1_104 ec12990_3722_1_56 (ec12990_3722_1_183 e (ec12990_3722_1_36 e) ec12990_3722_1_89 (nat_lit 1000) (ec12990_3722_1_178 e ec12990_3722_1_21 (ec12990_3722_1_36 e) (ec12990_3722_1_160 e) (ec12990_3722_1_172 e))) (ec12990_3722_1_179 e (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66650212)) (ec12990_3722_1_228 e)) (ec12990_3722_1_111 e).2.1))))) (ec12990_3722_1_190 e ec12990_3722_1_132 Bool.true (nat_lit 16383999) (ec12990_3722_1_191 e ec12990_3722_1_40 (ec12990_3722_1_139 e) ec12990_3722_1_73 ec12990_3722_1_101 (ec12990_3722_1_193 e ec12990_3722_1_22 ec12990_3722_1_55 (nat_lit 6552551424) (ec12990_3722_1_182 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429428010254336000)) (ec12990_3722_1_227 e))) (ec12990_3722_1_189 e ec12990_3722_1_19 (ec12990_3722_1_139 e) (ec12990_3722_1_128 e) (ec12990_3722_1_186 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec12990_3722_1_40 (ec12990_3722_1_123 e) (ec12990_3722_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) (Nat.add ec12990_3722_1_140 ec12990_3722_1_157) ec12990_3722_1_40 (ec12990_3722_1_123 e) (Nat.mul (nat_lit 6552551424) ec12990_3722_1_58) (ec12990_3722_1_43 ec12990_3722_1_18) (ec12990_3722_1_203 e (nat_lit 6552551424) (ec12990_3722_1_235 e)) (ec12990_3722_1_199 e ec12990_3722_1_18 (ec12990_3722_1_123 e) (ec12990_3722_1_162 e) (ec12990_3722_1_195 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_3722_1_196 e) ec12990_3722_1_140 ec12990_3722_1_157 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_3722_1_196 e) ec12990_3722_1_124 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_3722_1_196 e) ec12990_3722_1_47 (ec12990_3722_1_135 e) ec12990_3722_1_64 ec12990_3722_1_78 (ec12990_3722_1_200 e ec12990_3722_1_22 ec12990_3722_1_53 (nat_lit 100000) (ec12990_3722_1_199 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec12990_3722_1_232 e))) (ec12990_3722_1_197 e ec12990_3722_1_10 (ec12990_3722_1_135 e) ec12990_3722_1_71 (ec12990_3722_1_226 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) (Nat.add ec12990_3722_1_146 ec12990_3722_1_143) ec12990_3722_1_47 (ec12990_3722_1_135 e) (Nat.mul (nat_lit 100000) ec12990_3722_1_57) (ec12990_3722_1_48 ec12990_3722_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_3722_1_174 e) ec12990_3722_1_22 ec12990_3722_1_57 (nat_lit 100000) (ec12990_3722_1_173 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_3722_1_229 e))) (ec12990_3722_1_181 e ec12990_3722_1_3 (ec12990_3722_1_135 e) ec12990_3722_1_68 (ec12990_3722_1_223 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_3722_1_174 e) ec12990_3722_1_146 ec12990_3722_1_143 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_3722_1_174 e) ec12990_3722_1_130 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_3722_1_174 e) ec12990_3722_1_39 (ec12990_3722_1_38 e) ec12990_3722_1_76 ec12990_3722_1_92 (ec12990_3722_1_185 e ec12990_3722_1_22 ec12990_3722_1_50 (nat_lit 100) (ec12990_3722_1_181 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_3722_1_229 e))) (ec12990_3722_1_173 e ec12990_3722_1_14 (ec12990_3722_1_38 e) (ec12990_3722_1_161 e) (ec12990_3722_1_176 e)) (ec12990_3722_1_51 ec12990_3722_1_120 (ec12990_3722_1_38 e) (ec12990_3722_1_51 ec12990_3722_1_116 ec12990_3722_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_3722_1_116 ec12990_3722_1_39 ec12990_3722_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_3722_1_120 ec12990_3722_1_116 ec12990_3722_1_119.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_3722_1_118 (ec12990_3722_1_24 e) (ec12990_3722_1_1 e ec_h0).1 ec12990_3722_1_119.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_3722_1_174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3722_1_38 e)) (ec12990_3722_1_135 e) ec12990_3722_1_108 ec12990_3722_1_69 (ec12990_3722_1_185 e (ec12990_3722_1_38 e) ec12990_3722_1_95 (nat_lit 1000) (ec12990_3722_1_181 e ec12990_3722_1_14 (ec12990_3722_1_38 e) (ec12990_3722_1_161 e) (ec12990_3722_1_176 e))) (ec12990_3722_1_173 e ec12990_3722_1_3 (ec12990_3722_1_135 e) ec12990_3722_1_68 (ec12990_3722_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_3722_1_24 e) ec12990_3722_1_16 ((by decide +kernel))).2.2.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_3722_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3722_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3722_1_123 e) ec12990_3722_1_46) ec12990_3722_1_97 ec12990_3722_1_133 (ec12990_3722_1_200 e (ec12990_3722_1_135 e) ec12990_3722_1_85 (nat_lit 65536) (ec12990_3722_1_199 e ec12990_3722_1_10 (ec12990_3722_1_135 e) ec12990_3722_1_71 (ec12990_3722_1_226 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_3722_1_196 e) (ec12990_3722_1_123 e) ec12990_3722_1_46 ec12990_3722_1_90 ec12990_3722_1_72 (ec12990_3722_1_197 e ec12990_3722_1_18 (ec12990_3722_1_123 e) (ec12990_3722_1_162 e) (ec12990_3722_1_195 e)) (ec12990_3722_1_203 e (nat_lit 1048576) (ec12990_3722_1_235 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec12990_3722_1_123 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec12990_3722_1_24 e) ec12990_3722_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec12990_3722_1_139 e) (ec12990_3722_1_123 e) (ec12990_3722_1_126 e).2))))) (ec12990_3722_1_192 e ec12990_3722_1_103 ec12990_3722_1_148 Bool.true Bool.false (ec12990_3722_1_190 e ec12990_3722_1_65 Bool.true (nat_lit 107357002530553830) (ec12990_3722_1_191 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3722_1_22 (nat_lit 0) ec12990_3722_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_3722_1_187 e)) (ec12990_3722_1_233 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec12990_3722_1_190 e ec12990_3722_1_134 Bool.false (nat_lit 16383999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_3722_1_187 e) (ec12990_3722_1_139 e) (ec12990_3722_1_36 e) ec12990_3722_1_102 ec12990_3722_1_77 (ec12990_3722_1_182 e ec12990_3722_1_19 (ec12990_3722_1_139 e) (ec12990_3722_1_128 e) (ec12990_3722_1_186 e)) (ec12990_3722_1_189 e ec12990_3722_1_9 (ec12990_3722_1_36 e) ec12990_3722_1_84 (ec12990_3722_1_225 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_3722_1_127 e) (ec12990_3722_1_23 e) (ec12990_3722_1_240 e ec_h0) (ec12990_3722_1_129 e)))))) ((by decide +kernel))

private theorem ec12990_3847_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec12990_3847_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3847_1_0 e ec_h0).2

private theorem ec12990_3847_1_9 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3847_1_8 e ec_h0).1

private theorem ec12990_3847_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_19 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_19 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_19 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_19 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_19 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_19 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_19 e) → @LE.le Real Real.instLE (ec12990_3847_1_19 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_19 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_3847_1_19 e)

private theorem ec12990_3847_1_32 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LE.le Real Real.instLE (ec12990_3847_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_3847_1_21 e)

private theorem ec12990_3847_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_6 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3847_1_22 (ec12990_3847_1_6 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec12990_3847_1_8 e ec_h0).2

private theorem ec12990_3847_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_18)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_3847_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LE.le Real Real.instLE (ec12990_3847_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3847_1_32 e ec12990_3847_1_18 ((by decide +kernel))).2

private theorem ec12990_3847_1_45 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_15)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_15)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_3847_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LE.le Real Real.instLE (ec12990_3847_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_15) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3847_1_32 e ec12990_3847_1_15 ((by decide +kernel))).2

private theorem ec12990_3847_1_54 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_3847_1_49)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_3847_1_49)) ec12990_3847_1_49) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec12990_3847_1_49

private theorem ec12990_3847_1_65 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_3847_1_64 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_3847_1_64 e))) (ec12990_3847_1_64 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec12990_3847_1_64 e)

private theorem ec12990_3847_1_67 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_3847_1_64 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3847_1_65 e).1

private theorem ec12990_3847_1_75 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LT.lt Real Real.instLT (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LE.le Real Real.instLE (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_63 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_63 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)

private theorem ec12990_3847_1_76 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LT.lt Real Real.instLT (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)

private theorem ec12990_3847_1_78 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3847_1_76 e).2.2.2.2

private theorem ec12990_3847_1_119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_21 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_66 e) (ec12990_3847_1_21 e) (ec12990_3847_1_67 e) (ec12990_3847_1_9 e ec_h0)

private theorem ec12990_3847_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_83 e) ec12990_3847_1_59) (ec12990_3847_1_83 e) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec12990_3847_1_83 e) ec12990_3847_1_59 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec12990_3847_1_50 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 4)))

private theorem ec12990_3847_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_17 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)

private theorem ec12990_3847_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_17 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)

private theorem ec12990_3847_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_17 (ec12990_3847_1_163 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)

private theorem ec12990_3847_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_3847_1_172 e)

private theorem ec12990_3847_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_172 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec12990_3847_1_172 e)

private theorem ec12990_3847_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3847_1_76 e).1 ((ec12990_3847_1_44 e).1 (ec12990_3847_1_119 e ec_h0)) (ec12990_3847_1_43 e ec_h0)

private theorem ec12990_3847_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_172 e) ec12990_3847_1_38 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_172 e) ec12990_3847_1_52 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_172 e) (Nat.add ec12990_3847_1_38 ec12990_3847_1_52) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_3847_1_172 e) ec12990_3847_1_38 ec12990_3847_1_52

private theorem ec12990_3847_1_217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)) (ec12990_3847_1_83 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_17 ec12990_3847_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_170 e ec12990_3847_1_7 (ec12990_3847_1_83 e) (ec12990_3847_1_132 e) (ec12990_3847_1_171 e)

private theorem ec12990_3847_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_7 (ec12990_3847_1_132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_7 (ec12990_3847_1_83 e) (ec12990_3847_1_132 e) (ec12990_3847_1_171 e)

private theorem ec12990_3847_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_123 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_17 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_169 e (nat_lit 1) (ec12990_3847_1_123 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_3847_1_218 e)

private theorem ec12990_3847_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_90 (ec12990_3847_1_238 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)

private theorem ec12990_3847_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)

private theorem ec12990_3847_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)

private theorem ec12990_3847_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)

private theorem ec12990_3847_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_22 ec12990_3847_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_3847_1_22) (Nat.mul n ec12990_3847_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_251 e ec12990_3847_1_22 ec12990_3847_1_96

private theorem ec12990_3847_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_172 e) (Nat.add ec12990_3847_1_33 ec12990_3847_1_34) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_3847_1_172 e) (ec12990_3847_1_83 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_3847_1_123 e)) ec12990_3847_1_33 ec12990_3847_1_34 (ec12990_3847_1_169 e ec12990_3847_1_7 (ec12990_3847_1_83 e) (ec12990_3847_1_132 e) (ec12990_3847_1_171 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_3847_1_172 e) (ec12990_3847_1_123 e) ec12990_3847_1_25 (nat_lit 4) (ec12990_3847_1_170 e (nat_lit 1) (ec12990_3847_1_123 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_3847_1_218 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec12990_3847_1_123 e) (ec12990_3847_1_83 e) Bool.false (nat_lit 1) (nat_lit 3) (ec12990_3847_1_154 e))

private theorem ec12990_3847_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_89 (ec12990_3847_1_237 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_89 (ec12990_3847_1_127 e) (ec12990_3847_1_237 e) (ec12990_3847_1_240 e)

private theorem ec12990_3847_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_88 (ec12990_3847_1_236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_88 (ec12990_3847_1_30 e) (ec12990_3847_1_236 e) (ec12990_3847_1_259 e)

private theorem ec12990_3847_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_30 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_88) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_88 (ec12990_3847_1_30 e) (ec12990_3847_1_236 e) (ec12990_3847_1_259 e)

private theorem ec12990_3847_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_86 (ec12990_3847_1_234 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_86 (ec12990_3847_1_68 e) (ec12990_3847_1_234 e) (ec12990_3847_1_260 e)

private theorem ec12990_3847_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_84 (ec12990_3847_1_233 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_84 (ec12990_3847_1_14 e) (ec12990_3847_1_233 e) (ec12990_3847_1_262 e)

private theorem ec12990_3847_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_80 (ec12990_3847_1_231 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_80 (ec12990_3847_1_71 e) (ec12990_3847_1_231 e) (ec12990_3847_1_263 e)

private theorem ec12990_3847_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_14 e)) ec12990_3847_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e))) (Nat.add ec12990_3847_1_141 ec12990_3847_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_248 e (ec12990_3847_1_71 e) (ec12990_3847_1_14 e) ec12990_3847_1_141 ec12990_3847_1_143 (ec12990_3847_1_243 e ec12990_3847_1_80 (ec12990_3847_1_71 e) (ec12990_3847_1_231 e) (ec12990_3847_1_263 e))

private theorem ec12990_3847_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_77 (ec12990_3847_1_228 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_77 (ec12990_3847_1_85 e) (ec12990_3847_1_228 e) (ec12990_3847_1_264 e)

private theorem ec12990_3847_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_77 (ec12990_3847_1_85 e) (ec12990_3847_1_228 e) (ec12990_3847_1_264 e)

private theorem ec12990_3847_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_85 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_77 (ec12990_3847_1_85 e) (ec12990_3847_1_228 e) (ec12990_3847_1_264 e)

private theorem ec12990_3847_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_12) ec12990_3847_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12)) (Nat.add ec12990_3847_1_139 ec12990_3847_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_248 e (ec12990_3847_1_85 e) ec12990_3847_1_12 ec12990_3847_1_139 ec12990_3847_1_93 (ec12990_3847_1_268 e)

private theorem ec12990_3847_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_28 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_74 (ec12990_3847_1_28 e) (ec12990_3847_1_226 e) (ec12990_3847_1_266 e)

private theorem ec12990_3847_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_28 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_74 (ec12990_3847_1_28 e) (ec12990_3847_1_226 e) (ec12990_3847_1_266 e)

private theorem ec12990_3847_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_74 (ec12990_3847_1_226 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_74 (ec12990_3847_1_28 e) (ec12990_3847_1_226 e) (ec12990_3847_1_266 e)

private theorem ec12990_3847_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_3847_1_30 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_146 ec12990_3847_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e (ec12990_3847_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_3847_1_30 e)) ec12990_3847_1_146 ec12990_3847_1_152 (ec12990_3847_1_243 e ec12990_3847_1_86 (ec12990_3847_1_68 e) (ec12990_3847_1_234 e) (ec12990_3847_1_260 e)) (ec12990_3847_1_251 e (ec12990_3847_1_30 e) ec12990_3847_1_148 (nat_lit 10) (ec12990_3847_1_261 e))

private theorem ec12990_3847_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_146 ec12990_3847_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_273 e (ec12990_3847_1_45 e).2.1

private theorem ec12990_3847_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_28 e))) (Nat.mul (nat_lit 1000) ec12990_3847_1_135) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_244 e (ec12990_3847_1_28 e) ec12990_3847_1_135 (nat_lit 1000) (ec12990_3847_1_271 e)

private theorem ec12990_3847_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) (Nat.mul (nat_lit 2) ec12990_3847_1_134) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_251 e (ec12990_3847_1_28 e) ec12990_3847_1_134 (nat_lit 2) (ec12990_3847_1_270 e)

private theorem ec12990_3847_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_72 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_70 (ec12990_3847_1_72 e) (ec12990_3847_1_224 e) (ec12990_3847_1_272 e)

private theorem ec12990_3847_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_70 (ec12990_3847_1_72 e) (ec12990_3847_1_224 e) (ec12990_3847_1_272 e)

private theorem ec12990_3847_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_70 (ec12990_3847_1_224 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_70 (ec12990_3847_1_72 e) (ec12990_3847_1_224 e) (ec12990_3847_1_272 e)

private theorem ec12990_3847_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_196) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_196 Bool.false (nat_lit 49) (ec12990_3847_1_274 e)

private theorem ec12990_3847_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_72 e) ec12990_3847_1_131 → @Eq Real (ec12990_3847_1_72 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_28 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_140 ec12990_3847_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_28 e)) (ec12990_3847_1_72 e) ec12990_3847_1_140 ec12990_3847_1_131 (ec12990_3847_1_275 e)

private theorem ec12990_3847_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3847_1_72 e))) (Nat.mul (nat_lit 65536) ec12990_3847_1_133) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_244 e (ec12990_3847_1_72 e) ec12990_3847_1_133 (nat_lit 65536) (ec12990_3847_1_278 e)

private theorem ec12990_3847_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) (Nat.add ec12990_3847_1_147 ec12990_3847_1_144) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_246 e (ec12990_3847_1_68 e) (ec12990_3847_1_14 e) ec12990_3847_1_147 ec12990_3847_1_144 (ec12990_3847_1_242 e ec12990_3847_1_86 (ec12990_3847_1_68 e) (ec12990_3847_1_234 e) (ec12990_3847_1_260 e)) (ec12990_3847_1_242 e ec12990_3847_1_84 (ec12990_3847_1_14 e) (ec12990_3847_1_233 e) (ec12990_3847_1_262 e))

private theorem ec12990_3847_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_60 (ec12990_3847_1_220 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_60 (ec12990_3847_1_87 e) (ec12990_3847_1_220 e) (ec12990_3847_1_279 e)

private theorem ec12990_3847_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_60 (ec12990_3847_1_87 e) (ec12990_3847_1_220 e) (ec12990_3847_1_279 e)

private theorem ec12990_3847_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_87 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_60 (ec12990_3847_1_87 e) (ec12990_3847_1_220 e) (ec12990_3847_1_279 e)

private theorem ec12990_3847_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) ec12990_3847_1_165 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3847_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_136 ec12990_3847_1_165) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_253 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3847_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) ec12990_3847_1_136 ec12990_3847_1_165 (ec12990_3847_1_282 e)

private theorem ec12990_3847_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_71 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_30 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_153 ec12990_3847_1_142) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_30 e)) (ec12990_3847_1_71 e) ec12990_3847_1_153 ec12990_3847_1_142 (ec12990_3847_1_244 e (ec12990_3847_1_30 e) ec12990_3847_1_149 (nat_lit 1000) (ec12990_3847_1_243 e ec12990_3847_1_88 (ec12990_3847_1_30 e) (ec12990_3847_1_236 e) (ec12990_3847_1_259 e))) (ec12990_3847_1_242 e ec12990_3847_1_80 (ec12990_3847_1_71 e) (ec12990_3847_1_231 e) (ec12990_3847_1_263 e))

private theorem ec12990_3847_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_153 ec12990_3847_1_142) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_288 e (ec12990_3847_1_44 e).2.1

private theorem ec12990_3847_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) ec12990_3847_1_193 → @Eq Real (ec12990_3847_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_128 ec12990_3847_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e (ec12990_3847_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) ec12990_3847_1_128 ec12990_3847_1_193 (ec12990_3847_1_286 e)

private theorem ec12990_3847_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_56 (ec12990_3847_1_215 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_56 (ec12990_3847_1_69 e) (ec12990_3847_1_215 e) (ec12990_3847_1_284 e)

private theorem ec12990_3847_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_56 (ec12990_3847_1_69 e) (ec12990_3847_1_215 e) (ec12990_3847_1_284 e)

private theorem ec12990_3847_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_69 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_56 (ec12990_3847_1_69 e) (ec12990_3847_1_215 e) (ec12990_3847_1_284 e)

private theorem ec12990_3847_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_194) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_194 Bool.false (nat_lit 49) (ec12990_3847_1_289 e)

private theorem ec12990_3847_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) ec12990_3847_1_137 → @Eq Real (ec12990_3847_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_125 ec12990_3847_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e (ec12990_3847_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) ec12990_3847_1_125 ec12990_3847_1_137 (ec12990_3847_1_293 e)

private theorem ec12990_3847_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_87 e) ec12990_3847_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) (Nat.add ec12990_3847_1_126 ec12990_3847_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_246 e (ec12990_3847_1_69 e) (ec12990_3847_1_87 e) ec12990_3847_1_126 ec12990_3847_1_129 (ec12990_3847_1_292 e)

private theorem ec12990_3847_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_130 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_51 (ec12990_3847_1_130 e) (ec12990_3847_1_211 e) (ec12990_3847_1_291 e)

private theorem ec12990_3847_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_130 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_51 (ec12990_3847_1_130 e) (ec12990_3847_1_211 e) (ec12990_3847_1_291 e)

private theorem ec12990_3847_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_51 (ec12990_3847_1_211 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_51 (ec12990_3847_1_130 e) (ec12990_3847_1_211 e) (ec12990_3847_1_291 e)

private theorem ec12990_3847_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e))) (Nat.add ec12990_3847_1_141 ec12990_3847_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_265 e (ec12990_3847_1_243 e ec12990_3847_1_84 (ec12990_3847_1_14 e) (ec12990_3847_1_233 e) (ec12990_3847_1_262 e))

private theorem ec12990_3847_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_195 ec12990_3847_1_197) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_195 ec12990_3847_1_197 Bool.false Bool.false (ec12990_3847_1_294 e)

private theorem ec12990_3847_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_64 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_46 (ec12990_3847_1_64 e) (ec12990_3847_1_200 e) (ec12990_3847_1_299 e)

private theorem ec12990_3847_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_46 (ec12990_3847_1_200 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_46 (ec12990_3847_1_64 e) (ec12990_3847_1_200 e) (ec12990_3847_1_299 e)

private theorem ec12990_3847_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_64 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_46 (ec12990_3847_1_64 e) (ec12990_3847_1_200 e) (ec12990_3847_1_299 e)

private theorem ec12990_3847_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) ec12990_3847_1_181 → @Eq Real (ec12990_3847_1_130 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_121 ec12990_3847_1_181) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e (ec12990_3847_1_130 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) ec12990_3847_1_121 ec12990_3847_1_181 (ec12990_3847_1_297 e)

private theorem ec12990_3847_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_85 e) ec12990_3847_1_138 → @Eq Real (ec12990_3847_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_192 ec12990_3847_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e)) (ec12990_3847_1_85 e) ec12990_3847_1_192 ec12990_3847_1_138 (ec12990_3847_1_300 e)

private theorem ec12990_3847_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_31 ec12990_3847_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) (Nat.add ec12990_3847_1_118 ec12990_3847_1_102) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_246 e (ec12990_3847_1_64 e) ec12990_3847_1_31 ec12990_3847_1_118 ec12990_3847_1_102 (ec12990_3847_1_302 e)

private theorem ec12990_3847_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_73 e) ec12990_3847_1_115 → @Eq Real (ec12990_3847_1_73 e) (ec12990_3847_1_64 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_117 ec12990_3847_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (ec12990_3847_1_64 e) (ec12990_3847_1_73 e) ec12990_3847_1_117 ec12990_3847_1_115 (ec12990_3847_1_304 e)

private theorem ec12990_3847_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_73 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_42 (ec12990_3847_1_73 e) ec12990_3847_1_190 (ec12990_3847_1_303 e)

private theorem ec12990_3847_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_42 ec12990_3847_1_190 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_42 (ec12990_3847_1_73 e) ec12990_3847_1_190 (ec12990_3847_1_303 e)

private theorem ec12990_3847_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_73 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_42 (ec12990_3847_1_73 e) ec12990_3847_1_190 (ec12990_3847_1_303 e)

private theorem ec12990_3847_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_41 ec12990_3847_1_49 ec12990_3847_1_167 (ec12990_3847_1_310 e)

private theorem ec12990_3847_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_41 ec12990_3847_1_167 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_41 ec12990_3847_1_49 ec12990_3847_1_167 (ec12990_3847_1_310 e)

private theorem ec12990_3847_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_41 ec12990_3847_1_49 ec12990_3847_1_167 (ec12990_3847_1_310 e)

private theorem ec12990_3847_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_30 e) ec12990_3847_1_148 → @LE.le Real Real.instLE (ec12990_3847_1_73 e) (ec12990_3847_1_30 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_116 ec12990_3847_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_247 e (ec12990_3847_1_73 e) (ec12990_3847_1_30 e) ec12990_3847_1_116 ec12990_3847_1_148 (ec12990_3847_1_309 e)

private theorem ec12990_3847_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_3847_1_127 e) (ec12990_3847_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_150 ec12990_3847_1_120) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_253 e (ec12990_3847_1_127 e) (ec12990_3847_1_130 e) ec12990_3847_1_150 ec12990_3847_1_120 (ec12990_3847_1_243 e ec12990_3847_1_89 (ec12990_3847_1_127 e) (ec12990_3847_1_237 e) (ec12990_3847_1_240 e)) (ec12990_3847_1_298 e)

private theorem ec12990_3847_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_39 ec12990_3847_1_145 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_39 ec12990_3847_1_58 ec12990_3847_1_145 (ec12990_3847_1_313 e)

private theorem ec12990_3847_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_39 ec12990_3847_1_58 ec12990_3847_1_145 (ec12990_3847_1_313 e)

private theorem ec12990_3847_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_39 ec12990_3847_1_58 ec12990_3847_1_145 (ec12990_3847_1_313 e)

private theorem ec12990_3847_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_58 ec12990_3847_1_111 → @Eq Real ec12990_3847_1_58 ec12990_3847_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_114 ec12990_3847_1_111) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e ec12990_3847_1_49 ec12990_3847_1_58 ec12990_3847_1_114 ec12990_3847_1_111 (ec12990_3847_1_312 e)

private theorem ec12990_3847_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_36 ec12990_3847_1_95 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_36 ec12990_3847_1_57 ec12990_3847_1_95 (ec12990_3847_1_317 e)

private theorem ec12990_3847_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_36 ec12990_3847_1_57 ec12990_3847_1_95 (ec12990_3847_1_317 e)

private theorem ec12990_3847_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_36 ec12990_3847_1_57 ec12990_3847_1_95 (ec12990_3847_1_317 e)

private theorem ec12990_3847_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_28 e) ec12990_3847_1_134 → @LE.le Real Real.instLE ec12990_3847_1_58 (ec12990_3847_1_28 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_112 ec12990_3847_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_247 e ec12990_3847_1_58 (ec12990_3847_1_28 e) ec12990_3847_1_112 ec12990_3847_1_134 (ec12990_3847_1_319 e)

private theorem ec12990_3847_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_27 ec12990_3847_1_11 ec12990_3847_1_81 (ec12990_3847_1_321 e)

private theorem ec12990_3847_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_27 ec12990_3847_1_11 ec12990_3847_1_81 (ec12990_3847_1_321 e)

private theorem ec12990_3847_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_27 ec12990_3847_1_81 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_27 ec12990_3847_1_11 ec12990_3847_1_81 (ec12990_3847_1_321 e)

private theorem ec12990_3847_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_57)) (Nat.mul (nat_lit 100) ec12990_3847_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_244 e ec12990_3847_1_57 ec12990_3847_1_108 (nat_lit 100) (ec12990_3847_1_322 e)

private theorem ec12990_3847_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_16 ec12990_3847_1_10 ec12990_3847_1_53 (ec12990_3847_1_327 e)

private theorem ec12990_3847_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_16 ec12990_3847_1_10 ec12990_3847_1_53 (ec12990_3847_1_327 e)

private theorem ec12990_3847_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_16 ec12990_3847_1_53 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_16 ec12990_3847_1_10 ec12990_3847_1_53 (ec12990_3847_1_327 e)

private theorem ec12990_3847_1_332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) (Nat.mul (nat_lit 2) ec12990_3847_1_105) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_251 e ec12990_3847_1_11 ec12990_3847_1_105 (nat_lit 2) (ec12990_3847_1_325 e)

private theorem ec12990_3847_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_57 ec12990_3847_1_107 → @Eq Real ec12990_3847_1_11 ec12990_3847_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_104 ec12990_3847_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e ec12990_3847_1_11 ec12990_3847_1_57 ec12990_3847_1_104 ec12990_3847_1_107 (ec12990_3847_1_326 e)

private theorem ec12990_3847_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) ec12990_3847_1_99 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_110 ec12990_3847_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_253 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) ec12990_3847_1_110 ec12990_3847_1_99 (ec12990_3847_1_328 e)

private theorem ec12990_3847_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_3847_1_73 e) (ec12990_3847_1_30 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_116 ec12990_3847_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_315 e (ec12990_3847_1_261 e)

private theorem ec12990_3847_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_116 ec12990_3847_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_335 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_3847_1_66 e) (ec12990_3847_1_21 e) (ec12990_3847_1_9 e ec_h0) (ec12990_3847_1_67 e))

private theorem ec12990_3847_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_1 ec12990_3847_1_22 ec12990_3847_1_35 (ec12990_3847_1_331 e)

private theorem ec12990_3847_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_1 ec12990_3847_1_22 ec12990_3847_1_35 (ec12990_3847_1_331 e)

private theorem ec12990_3847_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_1 ec12990_3847_1_35 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_1 ec12990_3847_1_22 ec12990_3847_1_35 (ec12990_3847_1_331 e)

private theorem ec12990_3847_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10)) ec12990_3847_1_101 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec12990_3847_1_239 e) ec12990_3847_1_10 ec12990_3847_1_101 (ec12990_3847_1_330 e)

private theorem ec12990_3847_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) ec12990_3847_1_109 → @Eq Real ec12990_3847_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_103 ec12990_3847_1_109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e ec12990_3847_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) ec12990_3847_1_103 ec12990_3847_1_109 (ec12990_3847_1_329 e)

private theorem ec12990_3847_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49499)) ec12990_3847_1_183) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_183 Bool.false (nat_lit 49499) (ec12990_3847_1_336 e ec_h0)

private theorem ec12990_3847_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e (nat_lit 1) ec12990_3847_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1336554160686000)) (ec12990_3847_1_339 e)

private theorem ec12990_3847_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e (nat_lit 1) ec12990_3847_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1336554160686000)) (ec12990_3847_1_339 e)

private theorem ec12990_3847_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_22)) (Nat.mul (nat_lit 100) ec12990_3847_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_244 e ec12990_3847_1_22 ec12990_3847_1_97 (nat_lit 100) (ec12990_3847_1_338 e)

private theorem ec12990_3847_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_3847_1_22) (Nat.mul (nat_lit 1048576) ec12990_3847_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_254 e (nat_lit 1048576) (ec12990_3847_1_337 e)

private theorem ec12990_3847_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) (Nat.mul (nat_lit 70) ec12990_3847_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_254 e (nat_lit 70) (ec12990_3847_1_337 e)

private theorem ec12990_3847_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_12 ec12990_3847_1_94 → @Eq Real ec12990_3847_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_101 ec12990_3847_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10) ec12990_3847_1_12 ec12990_3847_1_101 ec12990_3847_1_94 (ec12990_3847_1_340 e)

private theorem ec12990_3847_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3847_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add (nat_lit 0) ec12990_3847_1_96) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_253 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3847_1_22 (nat_lit 0) ec12990_3847_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_3847_1_239 e)) (ec12990_3847_1_337 e)

private theorem ec12990_3847_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add (nat_lit 0) ec12990_3847_1_96) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_349 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec12990_3847_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_49 ec12990_3847_1_113 → @Eq Real ec12990_3847_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_100 ec12990_3847_1_113) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_22) ec12990_3847_1_49 ec12990_3847_1_100 ec12990_3847_1_113 (ec12990_3847_1_345 e)

private theorem ec12990_3847_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_72 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_28 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_140 ec12990_3847_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_281 e (ec12990_3847_1_277 e)

private theorem ec12990_3847_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_140 ec12990_3847_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_352 e (ec12990_3847_1_29 e ec12990_3847_1_18 ((by decide +kernel))).2.2.1

private theorem ec12990_3847_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 324351295477929)) ec12990_3847_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_98 Bool.true (nat_lit 324351295477929) (ec12990_3847_1_350 e)

private theorem ec12990_3847_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 3244031999)) ec12990_3847_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_185 Bool.false (nat_lit 3244031999) (ec12990_3847_1_353 e)

private theorem ec12990_3847_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_192 ec12990_3847_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_306 e (ec12990_3847_1_267 e)

private theorem ec12990_3847_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_192 ec12990_3847_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_356 e ((ec12990_3847_1_78 e).2.2.2.2.2.2.1 (ec12990_3847_1_178 e ec_h0))

private theorem ec12990_3847_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_125 ec12990_3847_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_295 e (ec12990_3847_1_276 e)

private theorem ec12990_3847_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_125 ec12990_3847_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_358 e (ec12990_3847_1_29 e ec12990_3847_1_13 ((by decide +kernel))).2.2.1

private theorem ec12990_3847_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_128 ec12990_3847_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_290 e (ec12990_3847_1_283 e)

private theorem ec12990_3847_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_128 ec12990_3847_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_360 e ((ec12990_3847_1_75 e).2.2.2.2.2.2.2.2.2.2.1 ((ec12990_3847_1_75 e).1 ((ec12990_3847_1_45 e).1 (ec12990_3847_1_119 e ec_h0)) (ec12990_3847_1_43 e ec_h0)))

private theorem ec12990_3847_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_208 Bool.false (nat_lit 49) (ec12990_3847_1_357 e ec_h0)

private theorem ec12990_3847_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_182 Bool.false (nat_lit 49) (ec12990_3847_1_359 e)

private theorem ec12990_3847_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_195 ec12990_3847_1_197) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_301 e (ec12990_3847_1_280 e)

private theorem ec12990_3847_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) (Nat.add ec12990_3847_1_126 ec12990_3847_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_296 e (ec12990_3847_1_285 e)

private theorem ec12990_3847_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_207) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_207 Bool.false (nat_lit 49) (ec12990_3847_1_361 e ec_h0)

private theorem ec12990_3847_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_216 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_184 ec12990_3847_1_216) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_184 ec12990_3847_1_216 Bool.false Bool.false (ec12990_3847_1_363 e)

private theorem ec12990_3847_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_209 ec12990_3847_1_222) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_209 ec12990_3847_1_222 Bool.false Bool.false (ec12990_3847_1_366 e ec_h0)

private theorem ec12990_3847_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_3847_1_58 (ec12990_3847_1_28 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_112 ec12990_3847_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_324 e (ec12990_3847_1_270 e)

private theorem ec12990_3847_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_112 ec12990_3847_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_369 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_3847_1_55 (ec12990_3847_1_19 e) (ec12990_3847_1_0 e ec_h0).1 ec12990_3847_1_54.1)

private theorem ec12990_3847_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 3244031999899)) ec12990_3847_1_179) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_179 Bool.false (nat_lit 3244031999899) (ec12990_3847_1_370 e ec_h0)

private theorem ec12990_3847_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_180 ec12990_3847_1_186) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_180 ec12990_3847_1_186 Bool.false Bool.false (ec12990_3847_1_371 e ec_h0)

private theorem ec12990_3847_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12)) (Nat.add ec12990_3847_1_139 ec12990_3847_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_269 e (ec12990_3847_1_344 e)

private theorem ec12990_3847_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_73 e) (ec12990_3847_1_64 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_117 ec12990_3847_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_308 e (ec12990_3847_1_311 e)

private theorem ec12990_3847_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_117 ec12990_3847_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_374 e (ec12990_3847_1_65 e).2

private theorem ec12990_3847_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_127 e) ec12990_3847_1_151 → @Eq Real (ec12990_3847_1_127 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_175 ec12990_3847_1_151) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12) (ec12990_3847_1_127 e) ec12990_3847_1_175 ec12990_3847_1_151 (ec12990_3847_1_373 e)

private theorem ec12990_3847_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49499)) ec12990_3847_1_176) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_176 Bool.false (nat_lit 49499) (ec12990_3847_1_375 e)

private theorem ec12990_3847_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_127 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_175 ec12990_3847_1_151) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_376 e (ec12990_3847_1_242 e ec12990_3847_1_89 (ec12990_3847_1_127 e) (ec12990_3847_1_237 e) (ec12990_3847_1_240 e))

private theorem ec12990_3847_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_175 ec12990_3847_1_151) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_378 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec12990_3847_1_123 e) (ec12990_3847_1_83 e) Bool.false (nat_lit 1) (nat_lit 4) (ec12990_3847_1_154 e) ((by decide +kernel))).1 (ec12990_3847_1_178 e ec_h0))

private theorem ec12990_3847_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_58 ec12990_3847_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_114 ec12990_3847_1_111) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_320 e (ec12990_3847_1_318 e)

private theorem ec12990_3847_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_114 ec12990_3847_1_111) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_380 e ec12990_3847_1_54.2

private theorem ec12990_3847_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_204) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_204 Bool.false (nat_lit 49) (ec12990_3847_1_379 e ec_h0)

private theorem ec12990_3847_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 3244031999899)) ec12990_3847_1_166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_166 Bool.false (nat_lit 3244031999899) (ec12990_3847_1_381 e)

private theorem ec12990_3847_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_206 ec12990_3847_1_202) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_206 ec12990_3847_1_202 Bool.false Bool.false (ec12990_3847_1_382 e ec_h0)

private theorem ec12990_3847_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_177 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_168 ec12990_3847_1_177) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_168 ec12990_3847_1_177 Bool.false Bool.false (ec12990_3847_1_383 e)

private theorem ec12990_3847_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) (Nat.add ec12990_3847_1_118 ec12990_3847_1_102) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_307 e (ec12990_3847_1_346 e)

private theorem ec12990_3847_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_11 ec12990_3847_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_104 ec12990_3847_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_333 e (ec12990_3847_1_323 e)

private theorem ec12990_3847_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_104 ec12990_3847_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_387 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec12990_3847_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_100 ec12990_3847_1_113) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_351 e (ec12990_3847_1_314 e)

private theorem ec12990_3847_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_100 ec12990_3847_1_113) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_389 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec12990_3847_1_49 ec12990_3847_1_22 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))

private theorem ec12990_3847_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_3847_1_158) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_158 Bool.false (nat_lit 99) (ec12990_3847_1_388 e)

private theorem ec12990_3847_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 3244031999899)) ec12990_3847_1_161) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_161 Bool.false (nat_lit 3244031999899) (ec12990_3847_1_390 e)

private theorem ec12990_3847_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_214 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_162 ec12990_3847_1_214) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_162 ec12990_3847_1_214 Bool.false Bool.false (ec12990_3847_1_391 e)

private theorem ec12990_3847_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_103 ec12990_3847_1_109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_341 e (ec12990_3847_1_332 e)

private theorem ec12990_3847_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_103 ec12990_3847_1_109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_394 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec12990_3847_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_164 ec12990_3847_1_187) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_164 ec12990_3847_1_187 Bool.false Bool.false (ec12990_3847_1_392 e)

private theorem ec12990_3847_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_130 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_121 ec12990_3847_1_181) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_305 e (ec12990_3847_1_365 e)

private theorem ec12990_3847_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_110 ec12990_3847_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_334 e (ec12990_3847_1_347 e)

private theorem ec12990_3847_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_110 ec12990_3847_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_398 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec12990_3847_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_157) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_157 Bool.false (nat_lit 49) (ec12990_3847_1_395 e)

private theorem ec12990_3847_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_159 ec12990_3847_1_212) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_159 ec12990_3847_1_212 Bool.true Bool.false (ec12990_3847_1_399 e)

private theorem ec12990_3847_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_101 ec12990_3847_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_348 e (ec12990_3847_1_343 e)

private theorem ec12990_3847_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_101 ec12990_3847_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_402 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 4))

private theorem ec12990_3847_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_155) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_155 Bool.false (nat_lit 49) (ec12990_3847_1_403 e)

private theorem ec12990_3847_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_160 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_156 ec12990_3847_1_160) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_156 ec12990_3847_1_160 Bool.false Bool.false (ec12990_3847_1_404 e)

private theorem ec12990_3847_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3847_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_136 ec12990_3847_1_165) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_287 e (ec12990_3847_1_386 e)

private theorem ec12990_3847_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_136 ec12990_3847_1_165) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_406 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec12990_3847_1_64 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec12990_3847_1_19 e) ec12990_3847_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec12990_3847_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49499)) ec12990_3847_1_198) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_198 Bool.true (nat_lit 49499) (ec12990_3847_1_407 e)

private theorem ec12990_3847_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_180 ec12990_3847_1_186) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_372 e ec_h0 (ec12990_3847_1_342 e ec_h0)

private theorem ec12990_3847_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_210 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_199 ec12990_3847_1_210) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_199 ec12990_3847_1_210 Bool.true Bool.false (ec12990_3847_1_408 e)

private theorem ec12990_3847_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_184 ec12990_3847_1_216) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_367 e (ec12990_3847_1_364 e)

private theorem ec12990_3847_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_164 ec12990_3847_1_187) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_396 e (ec12990_3847_1_355 e)

private theorem ec12990_3847_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_213 ec12990_3847_1_225) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_213 ec12990_3847_1_225 Bool.false Bool.false (ec12990_3847_1_412 e)

private theorem ec12990_3847_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_168 ec12990_3847_1_177) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_385 e (ec12990_3847_1_377 e)

private theorem ec12990_3847_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_199 ec12990_3847_1_210) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_410 e (ec12990_3847_1_362 e ec_h0)

private theorem ec12990_3847_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_232 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_223 ec12990_3847_1_232) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_223 ec12990_3847_1_232 Bool.true Bool.false (ec12990_3847_1_415 e ec_h0)

private theorem ec12990_3847_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_156 ec12990_3847_1_160) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_405 e (ec12990_3847_1_400 e)

private theorem ec12990_3847_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_221 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_203 ec12990_3847_1_221) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_203 ec12990_3847_1_221 Bool.false Bool.false (ec12990_3847_1_417 e)

private theorem ec12990_3847_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_162 ec12990_3847_1_214) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_393 e (ec12990_3847_1_409 e ec_h0)

private theorem ec12990_3847_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_159 ec12990_3847_1_212) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_401 e (ec12990_3847_1_414 e)

private theorem ec12990_3847_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_213 ec12990_3847_1_225) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_413 e (ec12990_3847_1_411 e)

private theorem ec12990_3847_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_203 ec12990_3847_1_221) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_418 e (ec12990_3847_1_419 e ec_h0)

private theorem ec12990_3847_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_255 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_230 ec12990_3847_1_255) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_230 ec12990_3847_1_255 Bool.false Bool.true (ec12990_3847_1_422 e ec_h0)

private theorem ec12990_3847_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e)) → @LT.lt Real Real.instLT (ec12990_3847_1_122 e) (ec12990_3847_1_124 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec12990_3847_1_124 e) (ec12990_3847_1_122 e) h

private theorem ec12990_3847_1_425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) (Nat.add ec12990_3847_1_256 ec12990_3847_1_258) (ec12990_3847_1_245 e ec12990_3847_1_256 ec12990_3847_1_258 Bool.true Bool.true (ec12990_3847_1_245 e ec12990_3847_1_229 ec12990_3847_1_235 Bool.true Bool.false (ec12990_3847_1_245 e ec12990_3847_1_205 ec12990_3847_1_219 Bool.true Bool.true (ec12990_3847_1_245 e ec12990_3847_1_191 ec12990_3847_1_106 Bool.true Bool.true (ec12990_3847_1_250 e ec12990_3847_1_189 Bool.true (nat_lit 49) (ec12990_3847_1_316 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec12990_3847_1_123 e) (ec12990_3847_1_124 e) (ec12990_3847_1_424 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_123 e) (nat_lit 0) ec12990_3847_1_26 (ec12990_3847_1_174 e) (ec12990_3847_1_227 e) (nat_lit 3) ((by decide +kernel)) (ec12990_3847_1_188 e Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_3847_1_172 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_83 e) (nat_lit 0) ec12990_3847_1_37 (ec12990_3847_1_173 e) (ec12990_3847_1_217 e) (ec12990_3847_1_178 e ec_h0)) (ec12990_3847_1_257 e)))))) (ec12990_3847_1_354 e)) (ec12990_3847_1_420 e)) (ec12990_3847_1_421 e)) (ec12990_3847_1_423 e ec_h0 (ec12990_3847_1_416 e ec_h0 (ec12990_3847_1_368 e ec_h0 (ec12990_3847_1_384 e ec_h0 (ec12990_3847_1_250 e ec12990_3847_1_201 Bool.false (nat_lit 49) (ec12990_3847_1_397 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_3847_1_62 e) (ec12990_3847_1_82 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_123 e) (ec12990_3847_1_124 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_123 e) (nat_lit 0) ec12990_3847_1_26 (ec12990_3847_1_174 e) (ec12990_3847_1_227 e) (nat_lit 3) ((by decide +kernel)) Bool.false (ec12990_3847_1_188 e Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_3847_1_172 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_83 e) (nat_lit 0) ec12990_3847_1_37 (ec12990_3847_1_173 e) (ec12990_3847_1_217 e) ((ec12990_3847_1_78 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec12990_3847_1_21 e) ec12990_3847_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_6 e) (ec12990_3847_1_43 e ec_h0)))) (ec12990_3847_1_257 e))) (ec12990_3847_1_424 e h)))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma executed_obstruction {u} (hf : f.Simulated u)
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hm : MatSmall e.ℓ M) (hv : ∀ i, VecSmall e.cap (v.η i))
    {m : e.Machine ℂ}
    (hn : Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) m)
    (hd : CloseDown G 0 (2*e.chip) e.goodPrec (m.full * mask T)) : False := by
  have hp : 100 ≤ e.goodPrec := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE ec12990_3722_1_116 (ec12990_3722_1_153 e)) (ec12990_3722_1_241 e ec_h0)))
  have hc : e.gas e.quota ≤ e.goodPrec/4 := (e.gas_le_s841 le_rfl).trans (by
    
      exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e)) (ec12990_3847_1_425 e ec_h0))))
  have ap : Machine.Approx (2*e.dust) (e.goodPrec-1) (v.ideal f M) m :=
    (v.approx_ideal hf M).symm_s841.trans hn (two_mul _).ge (by linarith) (by linarith)
  have h : Near (2*e.chip) (-(e.goodPrec/2)) (v.ideal f M).full m.full :=
    ap.full (ideal_bound_s841 f hm hv) e.quota_pos.le
      (by rw [chip, mul_left_comm]) (by linarith) (by linarith)
  exact ideal_obstruction_s841 hx hr ht
    (hd.near (near_mask h.symm T) (zero_add _).le (by linarith) (by linarith))

end Demo

variable {z : e.SampleData}

lemma victory (G : Strategy e.setup) (hw : w.Valid) (h : w.Good) (hz : z.Good (w.P false)) :
    Victory G w z := by
  obtain ⟨T,p,u,h⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw (show w.GoodAt u from ⟨T,p,h⟩)
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hl : Lattice e.ℓ X :=
    ⟨grid, fun b => ⟨e.ell_pos.le, hg b, hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M X e.s :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  refine executed_obstruction hf hl hr (Finset.subset_univ _) hm hv
    (fun _ => (Near.refl _ _).mono e.dust_nonneg le_rfl) (G := G) ?_
  rw [mask_univ, Matrix.mul_one]
  exact (hd.mono le_rfl (by linarith [e.chip_nonneg])).close _

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ## The mobile obstruction -/

lemma no_collapse [Compiler.Principle]
    (hw : w.Good) (hz : z.Good (w.P false))
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) : ¬ Collapse w z d :=
  obstruction_s841 (fun G h => victory G h hw hz) hd

end OAI.NumberTheory.Transcendence.Mobile.Layout

namespace OAI.NumberTheory.Transcendence.Mobile

theorem MobilePrinciple.assemblyStep_s841_oai [Compiler.Principle] : MobilePrinciple := by
  refine ⟨⌈Real.exp 100⌉₊, ?_⟩
  intro B _ _ c hs hc J _ _ _ hj w z hw hz d hd
  let e : Layout := ⟨c,B,J,hc,hj⟩
  have : e.Big := ⟨Nat.ceil_le.mp hs⟩
  exact Layout.no_collapse (e := e) hw hz hd

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep_s841_oai
