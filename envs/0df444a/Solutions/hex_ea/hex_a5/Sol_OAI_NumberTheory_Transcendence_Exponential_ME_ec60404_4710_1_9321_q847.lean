-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9321_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:24:31.61248+00:00
-- url     : https://prove2.me/submissions/53ba5e35-b549-4985-891c-dbb6c0f770c9

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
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
import Mathlib.NumberTheory.ArithmeticFunction.Misc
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
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_60.hex_52.Def_OAIQ847CP056

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

private theorem reps_zero (s : Slots b c) (m : Nat) : Reps s m 0 0 := by
  induction s with
  | nil => simp [Reps]
  | cons d y t ih => rw [Reps]; exact ⟨0, by simp, by simpa⟩

private theorem reps_add (s : Slots b c) (m n : Nat) (x x' : ℝ) (z z' : ℤ)
    (h : Reps s m x z) (k : Reps s n x' z') :
    Reps s (m + n) (x + x') (z + z') := by
  induction s generalizing x x' z z' with
  | nil =>
    simp only [Reps] at *
    simp [h.1, h.2, k.1, k.2]
  | cons d y t ih =>
    rw [Reps] at h k ⊢
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', k⟩ := k
    refine ⟨a + a', ?_, ?_⟩
    · rw [Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add ha ha')
    · rw [Int.cast_add, add_mul, add_mul, add_sub_add_comm, add_sub_add_comm z]
      exact ih _ _ _ _ h k

theorem full (b c : Nat) (s : Slots b c) : Suffix s s :=
  ⟨le_rfl, fun _ _ _ => id⟩

private theorem smaller (b d : Nat) : d ≤ up b d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos b)

section
variable (b c : Nat) (s : Slots b c) (d : Nat) (x : ℝ) (t : Slots b d)
variable (h : Suffix s (.cons d x t))
include h

theorem tail : Suffix s t :=
  ⟨(smaller b d).trans h.1, fun m y z r => h.2 m y z (by
    rw [Reps]; exact ⟨0, by simp, by simpa⟩)⟩

theorem atomP : Word ⟨b, c, s⟩ x (pos c d) := by
  refine ⟨1, d, h.2 1 x d ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c + d : Nat) : ℤ) - d
    rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c + d; omega

theorem atomM : Word ⟨b, c, s⟩ (RealTerm.neg x) (neg c d) := by
  have := (smaller b d).trans h.1
  refine ⟨1, -d, h.2 1 (-x) (-d) ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨-1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c - d : Nat) : ℤ) - -d
    rw [Nat.cast_sub (by omega), sub_neg_eq_add, sub_add_cancel, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c - d; omega

end

section
variable (e : Env)

theorem zeroP : Word e RealTerm.zero 0 :=
  ⟨0, 0, reps_zero _ _, by simp, by simp⟩

theorem zeroM : Word e (RealTerm.neg RealTerm.zero) 0 := by
  rw [RealTerm.neg, RealTerm.zero, neg_zero]; exact zeroP e

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

theorem addP (x y : ℝ) (k l : Nat) (h : Word e x k) (g : Word e y l) :
    Word e (add x y) (Nat.add k l) := by
  obtain ⟨m, z, r, d, b⟩ := h
  obtain ⟨n, z', r', d', b'⟩ := g
  refine ⟨m + n, z + z', reps_add _ _ _ _ _ _ _ r r', ?_, ?_⟩
  · change _ ∣ ((k + l : Nat) : ℤ) - _
    rw [Nat.cast_add, add_sub_add_comm]
    exact dvd_add d d'
  · rw [add_mul]
    exact Nat.add_le_add b b'

theorem scaleP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scale n x) (Nat.mul n k) := by
  change Word e (n * x) (n * k)
  induction n with
  | zero => simpa using zeroP e
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact addP e _ _ _ _ ih h

theorem scaleM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scale n x)) (Nat.mul n k) := by
  simpa using scaleP e (-x) k n h

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

theorem ofLE (p : x ≤ y) : Pass e (Nat.add k l) false :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 ≤ -x + y; simpa using add_le_add_right p (-x)⟩

theorem ofLT (p : x < y) : Pass e (Nat.add k l) true :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 < -x + y; simpa using add_lt_add_right p (-x)⟩

theorem ofEq (p : x = y) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.le

theorem ofEqRev (p : y = x) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.ge

end

theorem sum (k l : Nat) (s t : Bool) (h : Pass e k s) (g : Pass e l t) :
    Pass e (Nat.add k l) (s || t) := by
  obtain ⟨x, r, p⟩ := h
  obtain ⟨y, r', p'⟩ := g
  refine ⟨x + y, addP e _ _ _ _ r r', ?_⟩
  cases s <;> cases t
  · exact add_nonneg p p'
  · exact add_pos_of_nonneg_of_pos p p'
  · exact add_pos_of_pos_of_nonneg p p'
  · exact add_pos p p'

theorem mul (k : Nat) (s : Bool) (n : Nat) (h : Pass e k s) :
    Pass e (Nat.mul n.succ k) s := by
  obtain ⟨x, r, p⟩ := h
  refine ⟨_, scaleP e x k n.succ r, ?_⟩
  have pos : (0:ℝ) < n.succ := Nat.cast_pos.mpr n.succ_pos
  cases s
  · exact mul_nonneg pos.le p
  · exact mul_pos pos p

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

private theorem L_bound (hx : 0 ≤ x) : 65536 * L b x < x + 1048576 := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h, L_eq]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 17 by positivity)
  rw [Real.log_div h.ne' (by norm_num), Real.log_pow] at hlog
  rw [L_eq]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (den_pos _)).mpr
  push_cast at hlog
  nlinarith [den_ge b, Real.log_two_lt_d9]

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem log_rules (b : Bool) (x : ℝ) :
    (x ≤ 0 → 0 ≤ x → L b x = 0) ∧
    (0 ≤ x → 65536 ⋆ₗ L b x < x +ₗ (1048576 ⋆ₗ 1)) ∧
    (x ≤ 0 → 65536 ⋆ₗ L b x < (-ₗ x) +ₗ (1048576 ⋆ₗ 1)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro h g; simp [le_antisymm h g, L_eq]
  · simpa [RealTerm.add, RealTerm.scale] using L_bound (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using L_bound (b := b) (neg_nonneg.mpr h)

theorem one_rule : (0 : ℝ) < 1 := by norm_num
theorem log_one_rule (b : Bool) : L b 1 = 0 := by simp [L_eq]

theorem neg_rule (x : ℝ) : -x = -ₗ x := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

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

private theorem coeff_eq (n : Nat) (x : ℝ) : coeff n x = n * x := by
  by_cases h : n = 1
  · simp [h]; rfl
  · have : n.beq 1 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    rw [coeff, this]; rfl

theorem linear (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n (d + 1)) :
    coeff (d + 1) z = sgn s (coeff n x) := by
  unfold Scale at h
  rw [coeff_eq, h, coeff_eq]
  cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, mul_neg, ← mul_assoc,
    mul_div_cancel₀ _ (show ((d + 1 : Nat):ℝ) ≠ 0 by positivity)]

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

theorem npowLit (b : Bool) (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n ⋆ₗ L b x) ∧
    (0 ≤ x → x ≤ 0 → x ^ n = 0) :=
  ⟨fun p => pow_nonneg p n, fun p => pow_pos p n, npowLog b x n,
    fun p q => by rw [le_antisymm q p, zero_pow (show 0 < n from Nat.le_of_ble_eq_true hn).ne']⟩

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
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem liftLe (b : Bool) (x y : ℝ) (h : x ≤ y) (p : 0 < x) : Rules.L b x ≤ Rules.L b y :=
  Rules.compareLe b false false 0 0 x y p h

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

private theorem ec60404_4710_1_83 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)

private theorem ec60404_4710_1_178 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec60404_4710_1_51 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec60404_4710_1_51

private theorem ec60404_4710_1_238 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec60404_4710_1_143 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec60404_4710_1_143) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec60404_4710_1_143

private theorem ec60404_4710_1_804 :
    ∀ (j n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec60404_4710_1_730 j)

private theorem ec60404_4710_1_1139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Inv.inv Real Real.instInv ec60404_4710_1_961) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 4) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec60404_4710_1_961 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

private theorem ec60404_4710_1_1216 :
    ∀ (D : Nat) (R : Real) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_4710_1_1160 D R)

private theorem ec60404_4710_1_4870 :
    ∀ (D : Nat) (R : Real) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1216 D R

private theorem ec60404_4710_1_4966 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_111 z)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules z).1

private theorem ec60404_4710_1_4982 :
    ∀ (z : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_4710_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec60404_4710_1_111 z) ec60404_4710_1_173 (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_4984 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_4710_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4982 z).2

private theorem ec60404_4710_1_4988 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_4710_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4984 z).2.1

private theorem ec60404_4710_1_5009 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5013 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_4990 j D R z) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_4990 j D R z)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_4990 j D R z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_4990 j D R z) (nat_lit 1048576)

private theorem ec60404_4710_1_5015 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5016 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5129 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z)) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ (ec60404_4710_1_5013 j D R z (ec60404_4710_1_4896 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4918 j D R) (ec60404_4710_1_4953 z) (ec60404_4710_1_5009 j D R z))).1

private theorem ec60404_4710_1_5219 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (ec60404_4710_1_923 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z)) ec60404_4710_1_152)) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_5251 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5227 j D R z m genericMarker).1

private theorem ec60404_4710_1_5264 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5015 j D R z

private theorem ec60404_4710_1_5268 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z)) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5129 j D R z

private theorem ec60404_4710_1_5293 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5016 j D R z

private theorem ec60404_4710_1_5307 :
    ∀ (j m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) (ec60404_4710_1_5235 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_804 j (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5388 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_4710_1_5344 m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5344 m))) (ec60404_4710_1_5344 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_4710_1_5344 m)

private theorem ec60404_4710_1_5406 :
    ∀ (z m : Nat), @Eq Real (@Neg.neg Real Real.instNeg (ec60404_4710_1_5364 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5364 z m)) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec60404_4710_1_5364 z m)

private theorem ec60404_4710_1_5408 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5344 m))) (ec60404_4710_1_5344 m) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5388 m).2

private theorem ec60404_4710_1_5436 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_4870 D R (ec60404_4710_1_5296 j m)).2

private theorem ec60404_4710_1_5465 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5436 j D R m).2.1

private theorem ec60404_4710_1_5468 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5290 m) ec60404_4710_1_1045) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_4710_1_5290 m) ec60404_4710_1_1045 Bool.false (nat_lit 1) (nat_lit 4) ec60404_4710_1_1139

private theorem ec60404_4710_1_5491 :
    ∀ (z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5444 z m))) (ec60404_4710_1_5444 z m) :=
  fun (z m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_4710_1_5444 z m)).2

private theorem ec60404_4710_1_5602 :
    ∀ (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5487 z m)) :=
  fun (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false tiny (ec60404_4710_1_5487 z m) ht' ht

private theorem ec60404_4710_1_5611 :
    ∀ (j m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5296 j m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m))) :=
  fun (j m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_4710_1_5358 j m) (ec60404_4710_1_5296 j m)).2.2.1

private theorem ec60404_4710_1_5696 :
    ∀ (j m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5363 j m)) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5731 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ec60404_4710_1_5023 j D R z (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ @id (ec60404_4710_1_5023 j D R z (ec60404_4710_1_111 m)) (@ec60404_4710_1_178 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z) m (ec60404_4710_1_5251 j D R z m genericMarker).2)

private theorem ec60404_4710_1_5743 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec60404_4710_1_5290 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_5360 m) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 3) (ec60404_4710_1_5468 m)

private theorem ec60404_4710_1_5804 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5293 j D R z (nat_lit 2) (ec60404_4710_1_111 m) (ec60404_4710_1_5731 j D R z m genericMarker)

private theorem ec60404_4710_1_5874 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5293 j D R z (nat_lit 1) (ec60404_4710_1_5231 m) (ec60404_4710_1_5804 j D R z m genericMarker)

private theorem ec60404_4710_1_5892 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5288 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5288 m)) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5924 :
    ∀ (z m : Nat), @Eq Real (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5364 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5387 z m)) (ec60404_4710_1_5219 m)

private theorem ec60404_4710_1_6008 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_5382 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5264 j D R z (nat_lit 0) (ec60404_4710_1_5382 m) (ec60404_4710_1_5293 j D R z (nat_lit 0) (ec60404_4710_1_5321 m) (ec60404_4710_1_5874 j D R z m genericMarker))

private theorem ec60404_4710_1_6653 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6654 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6655 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6657 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6658 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6659 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6660 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6661 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6662 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6663 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6664 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6666 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6667 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6668 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6670 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_232 ec60404_4710_1_2564 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_2564) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6658 j D R z m tiny ec60404_4710_1_232 ec60404_4710_1_2564

private theorem ec60404_4710_1_6671 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z)) ec60404_4710_1_2834 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec60404_4710_1_4928 z))) (Nat.mul n ec60404_4710_1_2834) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6667 j D R z m tiny (ec60404_4710_1_4928 z) ec60404_4710_1_2834

private theorem ec60404_4710_1_6760 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2477 (ec60404_4710_1_6647 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2477 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6647 j D R z m tiny) (ec60404_4710_1_6653 j D R z m tiny)

private theorem ec60404_4710_1_6823 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2437 (ec60404_4710_1_6624 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2437 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6624 j D R z m tiny) (ec60404_4710_1_6760 j D R z m tiny)

private theorem ec60404_4710_1_6880 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2393 (ec60404_4710_1_6598 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2393 (ec60404_4710_1_5502 m) (ec60404_4710_1_6598 j D R z m tiny) (ec60404_4710_1_6823 j D R z m tiny)

private theorem ec60404_4710_1_6928 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2374 (ec60404_4710_1_6596 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2374 (ec60404_4710_1_5395 m) (ec60404_4710_1_6596 j D R z m tiny) (ec60404_4710_1_6880 j D R z m tiny)

private theorem ec60404_4710_1_6976 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2338 (ec60404_4710_1_6593 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2338 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6593 j D R z m tiny) (ec60404_4710_1_6928 j D R z m tiny)

private theorem ec60404_4710_1_6977 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5478 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_2338) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_2338 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6593 j D R z m tiny) (ec60404_4710_1_6928 j D R z m tiny)

private theorem ec60404_4710_1_7001 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2291 (ec60404_4710_1_6566 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2291 (ec60404_4710_1_5616 j m) (ec60404_4710_1_6566 j D R z m tiny) (ec60404_4710_1_6976 j D R z m tiny)

private theorem ec60404_4710_1_7015 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2259 (ec60404_4710_1_6543 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2259 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6543 j D R z m tiny) (ec60404_4710_1_7001 j D R z m tiny)

private theorem ec60404_4710_1_7028 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2193 (ec60404_4710_1_6538 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2193 (ec60404_4710_1_5328 m) (ec60404_4710_1_6538 j D R z m tiny) (ec60404_4710_1_7015 j D R z m tiny)

private theorem ec60404_4710_1_7048 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2168 (ec60404_4710_1_6529 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2168 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6529 j D R z m tiny) (ec60404_4710_1_7028 j D R z m tiny)

private theorem ec60404_4710_1_7056 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2131 (ec60404_4710_1_6521 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2131 (ec60404_4710_1_5604 j m) (ec60404_4710_1_6521 j D R z m tiny) (ec60404_4710_1_7048 j D R z m tiny)

private theorem ec60404_4710_1_7078 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2093 (ec60404_4710_1_6516 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2093 (ec60404_4710_1_5361 m) (ec60404_4710_1_6516 j D R z m tiny) (ec60404_4710_1_7056 j D R z m tiny)

private theorem ec60404_4710_1_7080 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5361 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_2093) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_2093 (ec60404_4710_1_5361 m) (ec60404_4710_1_6516 j D R z m tiny) (ec60404_4710_1_7056 j D R z m tiny)

private theorem ec60404_4710_1_7131 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5395 m) ec60404_4710_1_3501 → @Eq Real (ec60404_4710_1_5395 m) (ec60404_4710_1_5361 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3357 ec60404_4710_1_3501) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6664 j D R z m tiny (ec60404_4710_1_5361 m) (ec60404_4710_1_5395 m) ec60404_4710_1_3357 ec60404_4710_1_3501 (ec60404_4710_1_7080 j D R z m tiny)

private theorem ec60404_4710_1_7161 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2030 (ec60404_4710_1_6513 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2030 (ec60404_4710_1_4958 z) (ec60404_4710_1_6513 j D R z m tiny) (ec60404_4710_1_7078 j D R z m tiny)

private theorem ec60404_4710_1_7162 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_4958 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_2030) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_2030 (ec60404_4710_1_4958 z) (ec60404_4710_1_6513 j D R z m tiny) (ec60404_4710_1_7078 j D R z m tiny)

private theorem ec60404_4710_1_7243 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1978 (ec60404_4710_1_6507 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1978 (ec60404_4710_1_5290 m) (ec60404_4710_1_6507 j D R z m tiny) (ec60404_4710_1_7161 j D R z m tiny)

private theorem ec60404_4710_1_7244 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5290 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1978) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1978 (ec60404_4710_1_5290 m) (ec60404_4710_1_6507 j D R z m tiny) (ec60404_4710_1_7161 j D R z m tiny)

private theorem ec60404_4710_1_7245 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5290 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1978) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1978 (ec60404_4710_1_5290 m) (ec60404_4710_1_6507 j D R z m tiny) (ec60404_4710_1_7161 j D R z m tiny)

private theorem ec60404_4710_1_7288 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5425 m) ec60404_4710_1_3221 → @Eq Real (ec60404_4710_1_5425 m) (ec60404_4710_1_5290 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3312 ec60404_4710_1_3221) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6664 j D R z m tiny (ec60404_4710_1_5290 m) (ec60404_4710_1_5425 m) ec60404_4710_1_3312 ec60404_4710_1_3221 (ec60404_4710_1_7245 j D R z m tiny)

private theorem ec60404_4710_1_7303 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1920 (ec60404_4710_1_6506 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1920 (ec60404_4710_1_4896 z) (ec60404_4710_1_6506 j D R z m tiny) (ec60404_4710_1_7243 j D R z m tiny)

private theorem ec60404_4710_1_7304 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1920) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1920 (ec60404_4710_1_4896 z) (ec60404_4710_1_6506 j D R z m tiny) (ec60404_4710_1_7243 j D R z m tiny)

private theorem ec60404_4710_1_7332 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z))) (Nat.mul (nat_lit 1048576) ec60404_4710_1_3295) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6667 j D R z m tiny (ec60404_4710_1_4896 z) ec60404_4710_1_3295 (nat_lit 1048576) (ec60404_4710_1_7304 j D R z m tiny)

private theorem ec60404_4710_1_7358 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1861 (ec60404_4710_1_6497 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1861 (ec60404_4710_1_5463 z m) (ec60404_4710_1_6497 j D R z m tiny) (ec60404_4710_1_7303 j D R z m tiny)

private theorem ec60404_4710_1_7380 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5292 j D R z) ec60404_4710_1_2898 → @LE.le Real Real.instLE (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3314 ec60404_4710_1_2898) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6662 j D R z m tiny (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) ec60404_4710_1_3314 ec60404_4710_1_2898 (ec60404_4710_1_7332 j D R z m tiny)

private theorem ec60404_4710_1_7427 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1828 (ec60404_4710_1_6485 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1828 (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_6485 j D R z m tiny) (ec60404_4710_1_7358 j D R z m tiny)

private theorem ec60404_4710_1_7432 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_5478 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3398 ec60404_4710_1_3484) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6659 j D R z m tiny (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_5478 j D R m) ec60404_4710_1_3398 ec60404_4710_1_3484 (ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_2168 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6529 j D R z m tiny) (ec60404_4710_1_7028 j D R z m tiny)) (ec60404_4710_1_6977 j D R z m tiny)

private theorem ec60404_4710_1_7434 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3398 ec60404_4710_1_3484) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7432 j D R z m tiny (ec60404_4710_1_5465 j D R m)

private theorem ec60404_4710_1_7458 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_4223) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4223 Bool.false (nat_lit 99) (ec60404_4710_1_7434 j D R z m tiny)

private theorem ec60404_4710_1_7471 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1755 (ec60404_4710_1_6481 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1755 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6481 j D R z m tiny) (ec60404_4710_1_7427 j D R z m tiny)

private theorem ec60404_4710_1_7472 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5426 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1755) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1755 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6481 j D R z m tiny) (ec60404_4710_1_7427 j D R z m tiny)

private theorem ec60404_4710_1_7474 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5395 m) (ec60404_4710_1_5361 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3357 ec60404_4710_1_3501) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7131 j D R z m tiny (ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_2374 (ec60404_4710_1_5395 m) (ec60404_4710_1_6596 j D R z m tiny) (ec60404_4710_1_6880 j D R z m tiny))

private theorem ec60404_4710_1_7477 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3357 ec60404_4710_1_3501) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7474 j D R z m tiny (ec60404_4710_1_5892 m)

private theorem ec60404_4710_1_7492 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4436 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4229 ec60404_4710_1_4436) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4229 ec60404_4710_1_4436 Bool.false Bool.false (ec60404_4710_1_7458 j D R z m tiny)

private theorem ec60404_4710_1_7506 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5416 j m) ec60404_4710_1_3429 → @Eq Real (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3241 ec60404_4710_1_3429) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6659 j D R z m tiny (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_3241 ec60404_4710_1_3429 (ec60404_4710_1_7472 j D R z m tiny)

private theorem ec60404_4710_1_7511 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 4294960742399)) ec60404_4710_1_4215) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4215 Bool.false (nat_lit 4294960742399) (ec60404_4710_1_7477 j D R z m tiny)

private theorem ec60404_4710_1_7521 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5360 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1686) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1686 (ec60404_4710_1_5360 m) (ec60404_4710_1_6472 j D R z m tiny) (ec60404_4710_1_7471 j D R z m tiny)

private theorem ec60404_4710_1_7522 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1686) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1686 (ec60404_4710_1_5360 m) (ec60404_4710_1_6472 j D R z m tiny) (ec60404_4710_1_7471 j D R z m tiny)

private theorem ec60404_4710_1_7523 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1686 (ec60404_4710_1_6472 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1686 (ec60404_4710_1_5360 m) (ec60404_4710_1_6472 j D R z m tiny) (ec60404_4710_1_7471 j D R z m tiny)

private theorem ec60404_4710_1_7547 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5604 j m) (ec60404_4710_1_5616 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3386 ec60404_4710_1_3459) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6659 j D R z m tiny (ec60404_4710_1_5604 j m) (ec60404_4710_1_5616 j m) ec60404_4710_1_3386 ec60404_4710_1_3459 (ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_2131 (ec60404_4710_1_5604 j m) (ec60404_4710_1_6521 j D R z m tiny) (ec60404_4710_1_7048 j D R z m tiny)) (ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_2291 (ec60404_4710_1_5616 j m) (ec60404_4710_1_6566 j D R z m tiny) (ec60404_4710_1_6976 j D R z m tiny))

private theorem ec60404_4710_1_7549 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3386 ec60404_4710_1_3459) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7547 j D R z m tiny (ec60404_4710_1_5611 j m)

private theorem ec60404_4710_1_7550 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_3796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4225 ec60404_4710_1_3796) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4225 ec60404_4710_1_3796 Bool.false Bool.false (ec60404_4710_1_7511 j D R z m tiny)

private theorem ec60404_4710_1_7560 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_4710_1_5360 m)) (Nat.mul (nat_lit 4) ec60404_4710_1_3195) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6658 j D R z m tiny (ec60404_4710_1_5360 m) ec60404_4710_1_3195 (nat_lit 4) (ec60404_4710_1_7521 j D R z m tiny)

private theorem ec60404_4710_1_7561 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5461 m) ec60404_4710_1_3181 → @Eq Real (ec60404_4710_1_5461 m) (ec60404_4710_1_5360 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3193 ec60404_4710_1_3181) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6664 j D R z m tiny (ec60404_4710_1_5360 m) (ec60404_4710_1_5461 m) ec60404_4710_1_3193 ec60404_4710_1_3181 (ec60404_4710_1_7522 j D R z m tiny)

private theorem ec60404_4710_1_7586 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5461 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1663) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1663 (ec60404_4710_1_5461 m) (ec60404_4710_1_6428 j D R z m tiny) (ec60404_4710_1_7523 j D R z m tiny)

private theorem ec60404_4710_1_7587 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1663 (ec60404_4710_1_6428 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1663 (ec60404_4710_1_5461 m) (ec60404_4710_1_6428 j D R z m tiny) (ec60404_4710_1_7523 j D R z m tiny)

private theorem ec60404_4710_1_7593 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_4210) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4210 Bool.false (nat_lit 99) (ec60404_4710_1_7549 j D R z m tiny)

private theorem ec60404_4710_1_7632 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1597 (ec60404_4710_1_6422 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1597 (ec60404_4710_1_5364 z m) (ec60404_4710_1_6422 j D R z m tiny) (ec60404_4710_1_7587 j D R z m tiny)

private theorem ec60404_4710_1_7633 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5364 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1597) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1597 (ec60404_4710_1_5364 z m) (ec60404_4710_1_6422 j D R z m tiny) (ec60404_4710_1_7587 j D R z m tiny)

private theorem ec60404_4710_1_7634 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5364 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1597) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1597 (ec60404_4710_1_5364 z m) (ec60404_4710_1_6422 j D R z m tiny) (ec60404_4710_1_7587 j D R z m tiny)

private theorem ec60404_4710_1_7675 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1512 (ec60404_4710_1_6391 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1512 (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_6391 j D R z m tiny) (ec60404_4710_1_7632 j D R z m tiny)

private theorem ec60404_4710_1_7712 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1467 (ec60404_4710_1_6342 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1467 (ec60404_4710_1_5172 tiny) (ec60404_4710_1_6342 j D R z m tiny) (ec60404_4710_1_7675 j D R z m tiny)

private theorem ec60404_4710_1_7713 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5172 tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1467) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1467 (ec60404_4710_1_5172 tiny) (ec60404_4710_1_6342 j D R z m tiny) (ec60404_4710_1_7675 j D R z m tiny)

private theorem ec60404_4710_1_7744 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5525 z m) ec60404_4710_1_3014 → @LE.le Real Real.instLE (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5525 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3103 ec60404_4710_1_3014) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6662 j D R z m tiny (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5525 z m) ec60404_4710_1_3103 ec60404_4710_1_3014 (ec60404_4710_1_7713 j D R z m tiny)

private theorem ec60404_4710_1_7751 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1449 (ec60404_4710_1_6233 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1449 (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_6233 j D R z m) (ec60404_4710_1_7712 j D R z m tiny)

private theorem ec60404_4710_1_7799 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5444 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1391) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1391 (ec60404_4710_1_5444 z m) (ec60404_4710_1_6205 j D R z m) (ec60404_4710_1_7751 j D R z m tiny)

private theorem ec60404_4710_1_7800 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5444 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1391) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1391 (ec60404_4710_1_5444 z m) (ec60404_4710_1_6205 j D R z m) (ec60404_4710_1_7751 j D R z m tiny)

private theorem ec60404_4710_1_7801 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1391 (ec60404_4710_1_6205 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1391 (ec60404_4710_1_5444 z m) (ec60404_4710_1_6205 j D R z m) (ec60404_4710_1_7751 j D R z m tiny)

private theorem ec60404_4710_1_7824 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3407 ec60404_4710_1_3325) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6664 j D R z m tiny (ec60404_4710_1_5328 m) (ec60404_4710_1_5290 m) ec60404_4710_1_3407 ec60404_4710_1_3325 (ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_2193 (ec60404_4710_1_5328 m) (ec60404_4710_1_6538 j D R z m tiny) (ec60404_4710_1_7015 j D R z m tiny)) (ec60404_4710_1_7244 j D R z m tiny)

private theorem ec60404_4710_1_7825 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3407 ec60404_4710_1_3325) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7824 j D R z m tiny (ec60404_4710_1_5219 m)

private theorem ec60404_4710_1_7833 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5381 z m) ec60404_4710_1_3150 → @Eq Real (ec60404_4710_1_5444 z m) (ec60404_4710_1_5381 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3042 ec60404_4710_1_3150) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6659 j D R z m tiny (ec60404_4710_1_5444 z m) (ec60404_4710_1_5381 z m) ec60404_4710_1_3042 ec60404_4710_1_3150 (ec60404_4710_1_7800 j D R z m tiny)

private theorem ec60404_4710_1_7840 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5525 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1334) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1334 (ec60404_4710_1_5525 z m) (ec60404_4710_1_6139 j D R z m) (ec60404_4710_1_7801 j D R z m tiny)

private theorem ec60404_4710_1_7841 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1334 (ec60404_4710_1_6139 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1334 (ec60404_4710_1_5525 z m) (ec60404_4710_1_6139 j D R z m) (ec60404_4710_1_7801 j D R z m tiny)

private theorem ec60404_4710_1_7842 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5525 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1334) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1334 (ec60404_4710_1_5525 z m) (ec60404_4710_1_6139 j D R z m) (ec60404_4710_1_7801 j D R z m tiny)

private theorem ec60404_4710_1_7863 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 24)) ec60404_4710_1_4170) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4170 Bool.false (nat_lit 24) (ec60404_4710_1_7825 j D R z m tiny)

private theorem ec60404_4710_1_7877 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5444 z m) ec60404_4710_1_3044 → @Eq Real (ec60404_4710_1_5525 z m) (ec60404_4710_1_5444 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2993 ec60404_4710_1_3044) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6659 j D R z m tiny (ec60404_4710_1_5525 z m) (ec60404_4710_1_5444 z m) ec60404_4710_1_2993 ec60404_4710_1_3044 (ec60404_4710_1_7840 j D R z m tiny)

private theorem ec60404_4710_1_7883 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5382 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1282) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1282 (ec60404_4710_1_5382 m) (ec60404_4710_1_6083 j D R z m) (ec60404_4710_1_7841 j D R z m tiny)

private theorem ec60404_4710_1_7884 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1282 (ec60404_4710_1_6083 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1282 (ec60404_4710_1_5382 m) (ec60404_4710_1_6083 j D R z m) (ec60404_4710_1_7841 j D R z m tiny)

private theorem ec60404_4710_1_7898 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4219 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4176 ec60404_4710_1_4219) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4176 ec60404_4710_1_4219 Bool.false Bool.false (ec60404_4710_1_7863 j D R z m tiny)

private theorem ec60404_4710_1_7932 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1235 (ec60404_4710_1_6056 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1235 (ec60404_4710_1_5321 m) (ec60404_4710_1_6056 j D R z m) (ec60404_4710_1_7884 j D R z m tiny)

private theorem ec60404_4710_1_7968 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1166 (ec60404_4710_1_6035 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1166 (ec60404_4710_1_5231 m) (ec60404_4710_1_6035 j D R z m) (ec60404_4710_1_7932 j D R z m tiny)

private theorem ec60404_4710_1_7982 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3241 ec60404_4710_1_3429) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7506 j D R z m tiny (ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_2259 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6543 j D R z m tiny) (ec60404_4710_1_7001 j D R z m tiny))

private theorem ec60404_4710_1_7987 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3241 ec60404_4710_1_3429) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7982 j D R z m tiny (ec60404_4710_1_5696 j m)

private theorem ec60404_4710_1_8003 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1119 (ec60404_4710_1_6007 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1119 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6007 j D R z m) (ec60404_4710_1_7968 j D R z m tiny)

private theorem ec60404_4710_1_8004 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5292 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1119) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1119 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6007 j D R z m) (ec60404_4710_1_7968 j D R z m tiny)

private theorem ec60404_4710_1_8005 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5292 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1119) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1119 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6007 j D R z m) (ec60404_4710_1_7968 j D R z m tiny)

private theorem ec60404_4710_1_8027 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 4294960742399)) ec60404_4710_1_4143) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4143 Bool.false (nat_lit 4294960742399) (ec60404_4710_1_7987 j D R z m tiny)

private theorem ec60404_4710_1_8050 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5382 m) ec60404_4710_1_2973 → @LT.lt Real Real.instLT (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2883 ec60404_4710_1_2973) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) ec60404_4710_1_2883 ec60404_4710_1_2973 (ec60404_4710_1_8004 j D R z m tiny)

private theorem ec60404_4710_1_8052 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1089 (ec60404_4710_1_5979 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1089 (ec60404_4710_1_4948 z) (ec60404_4710_1_5979 j D R z m) (ec60404_4710_1_8003 j D R z m tiny)

private theorem ec60404_4710_1_8062 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4014 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4153 ec60404_4710_1_4014) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4153 ec60404_4710_1_4014 Bool.false Bool.false (ec60404_4710_1_8027 j D R z m tiny)

private theorem ec60404_4710_1_8095 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1030 (ec60404_4710_1_5960 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1030 (ec60404_4710_1_4928 z) (ec60404_4710_1_5960 j D R z m) (ec60404_4710_1_8052 j D R z m tiny)

private theorem ec60404_4710_1_8097 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1030) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1030 (ec60404_4710_1_4928 z) (ec60404_4710_1_5960 j D R z m) (ec60404_4710_1_8052 j D R z m tiny)

private theorem ec60404_4710_1_8141 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4928 z))) (Nat.mul (nat_lit 65536) ec60404_4710_1_2834) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6671 j D R z m tiny (nat_lit 65536) (ec60404_4710_1_8097 j D R z m tiny)

private theorem ec60404_4710_1_8142 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 43) (ec60404_4710_1_4928 z))) (Nat.mul (nat_lit 43) ec60404_4710_1_2834) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6671 j D R z m tiny (nat_lit 43) (ec60404_4710_1_8097 j D R z m tiny)

private theorem ec60404_4710_1_8151 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_966) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_966 (ec60404_4710_1_111 z) (ec60404_4710_1_5936 j D R z m) (ec60404_4710_1_8095 j D R z m tiny)

private theorem ec60404_4710_1_8152 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_966 (ec60404_4710_1_5936 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_966 (ec60404_4710_1_111 z) (ec60404_4710_1_5936 j D R z m) (ec60404_4710_1_8095 j D R z m tiny)

private theorem ec60404_4710_1_8184 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_4958 z) ec60404_4710_1_3331 → @Eq Real (ec60404_4710_1_4958 z) (ec60404_4710_1_4946 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2863 ec60404_4710_1_3331) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6664 j D R z m tiny (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_2863 ec60404_4710_1_3331 (ec60404_4710_1_8142 j D R z m tiny)

private theorem ec60404_4710_1_8185 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_4924 z) ec60404_4710_1_3739 → @LT.lt Real Real.instLT (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2876 ec60404_4710_1_3739) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) ec60404_4710_1_2876 ec60404_4710_1_3739 (ec60404_4710_1_8141 j D R z m tiny)

private theorem ec60404_4710_1_8188 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_379 ec60404_4710_1_2584 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2825 ec60404_4710_1_2584) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6660 j D R z m tiny (ec60404_4710_1_111 z) ec60404_4710_1_379 ec60404_4710_1_2825 ec60404_4710_1_2584 (ec60404_4710_1_8151 j D R z m tiny)

private theorem ec60404_4710_1_8190 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5387 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_913) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_913 (ec60404_4710_1_5387 z m) (ec60404_4710_1_5868 j D R m) (ec60404_4710_1_8152 j D R z m tiny)

private theorem ec60404_4710_1_8191 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_913 (ec60404_4710_1_5868 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_913 (ec60404_4710_1_5387 z m) (ec60404_4710_1_5868 j D R m) (ec60404_4710_1_8152 j D R z m tiny)

private theorem ec60404_4710_1_8222 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5364 z m) ec60404_4710_1_3147 → @Eq Real (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2788 ec60404_4710_1_3147) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6664 j D R z m tiny (ec60404_4710_1_5387 z m) (ec60404_4710_1_5364 z m) ec60404_4710_1_2788 ec60404_4710_1_3147 (ec60404_4710_1_8190 j D R z m tiny)

private theorem ec60404_4710_1_8225 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) ec60404_4710_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_828) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_828 ec60404_4710_1_135 (ec60404_4710_1_5839 j D R m) (ec60404_4710_1_8191 j D R z m tiny)

private theorem ec60404_4710_1_8226 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_828 (ec60404_4710_1_5839 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_828 ec60404_4710_1_135 (ec60404_4710_1_5839 j D R m) (ec60404_4710_1_8191 j D R z m tiny)

private theorem ec60404_4710_1_8263 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_771 (ec60404_4710_1_5784 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_771 (ec60404_4710_1_5232 m) (ec60404_4710_1_5784 j D R m) (ec60404_4710_1_8226 j D R z m tiny)

private theorem ec60404_4710_1_8285 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) ec60404_4710_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_568) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_568 ec60404_4710_1_130 (ec60404_4710_1_5745 j D R m) (ec60404_4710_1_8263 j D R z m tiny)

private theorem ec60404_4710_1_8286 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_568 (ec60404_4710_1_5745 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_568 ec60404_4710_1_130 (ec60404_4710_1_5745 j D R m) (ec60404_4710_1_8263 j D R z m tiny)

private theorem ec60404_4710_1_8287 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_130) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_568) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_568 ec60404_4710_1_130 (ec60404_4710_1_5745 j D R m) (ec60404_4710_1_8263 j D R z m tiny)

private theorem ec60404_4710_1_8297 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_130)) ec60404_4710_1_2695 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_130 ec60404_4710_1_2695 (ec60404_4710_1_8285 j D R z m tiny)

private theorem ec60404_4710_1_8298 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_1001 ec60404_4710_1_2667 → @Eq Real ec60404_4710_1_130 ec60404_4710_1_1001 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2685 ec60404_4710_1_2667) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6659 j D R z m tiny ec60404_4710_1_130 ec60404_4710_1_1001 ec60404_4710_1_2685 ec60404_4710_1_2667 (ec60404_4710_1_8287 j D R z m tiny)

private theorem ec60404_4710_1_8299 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_442 (ec60404_4710_1_5713 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_442 ec60404_4710_1_1001 (ec60404_4710_1_5713 j D R m) (ec60404_4710_1_8286 j D R z m tiny)

private theorem ec60404_4710_1_8300 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_1001) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_442) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_442 ec60404_4710_1_1001 (ec60404_4710_1_5713 j D R m) (ec60404_4710_1_8286 j D R z m tiny)

private theorem ec60404_4710_1_8301 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_442) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_442 ec60404_4710_1_1001 (ec60404_4710_1_5713 j D R m) (ec60404_4710_1_8286 j D R z m tiny)

private theorem ec60404_4710_1_8324 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_135 ec60404_4710_1_2760 → @Eq Real ec60404_4710_1_135 ec60404_4710_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2695 ec60404_4710_1_2760) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6664 j D R z m tiny ec60404_4710_1_157 ec60404_4710_1_135 ec60404_4710_1_2695 ec60404_4710_1_2760 (ec60404_4710_1_8297 j D R z m tiny)

private theorem ec60404_4710_1_8328 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_4710_1_1001)) (Nat.mul (nat_lit 100) ec60404_4710_1_2664) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6667 j D R z m tiny ec60404_4710_1_1001 ec60404_4710_1_2664 (nat_lit 100) (ec60404_4710_1_8300 j D R z m tiny)

private theorem ec60404_4710_1_8329 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_305 (ec60404_4710_1_5626 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_305 (ec60404_4710_1_5204 D R) (ec60404_4710_1_5626 j D R m) (ec60404_4710_1_8299 j D R z m tiny)

private theorem ec60404_4710_1_8353 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_395 ec60404_4710_1_2582 → @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2701 ec60404_4710_1_2582) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_2701 ec60404_4710_1_2582 (ec60404_4710_1_8328 j D R z m tiny)

private theorem ec60404_4710_1_8356 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_151 ec60404_4710_1_1095 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_151 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1095 (ec60404_4710_1_8329 j D R z m tiny)

private theorem ec60404_4710_1_8377 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_8 ec60404_4710_1_576 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_8 ec60404_4710_1_364 ec60404_4710_1_576 (ec60404_4710_1_8356 j D R z m tiny)

private theorem ec60404_4710_1_8379 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) ec60404_4710_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_8) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_8 ec60404_4710_1_364 ec60404_4710_1_576 (ec60404_4710_1_8356 j D R z m tiny)

private theorem ec60404_4710_1_8386 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5425 m) (ec60404_4710_1_5290 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3312 ec60404_4710_1_3221) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7288 j D R z m tiny (ec60404_4710_1_7560 j D R z m tiny)

private theorem ec60404_4710_1_8389 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3312 ec60404_4710_1_3221) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8386 j D R z m tiny (ec60404_4710_1_5743 m)

private theorem ec60404_4710_1_8399 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1569273039322387588093571004596561740600893594530111238974600)) (ec60404_4710_1_8377 j D R z m tiny)

private theorem ec60404_4710_1_8405 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 24)) ec60404_4710_1_4096) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4096 Bool.false (nat_lit 24) (ec60404_4710_1_8389 j D R z m tiny)

private theorem ec60404_4710_1_8416 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add (nat_lit 0) ec60404_4710_1_2595) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6664 j D R z m tiny OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 (nat_lit 0) ec60404_4710_1_2595 (ec60404_4710_1_6668 j D R z m tiny) (ec60404_4710_1_8379 j D R z m tiny)

private theorem ec60404_4710_1_8418 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_4710_1_232) (Nat.mul (nat_lit 70) ec60404_4710_1_2564) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6670 j D R z m tiny (nat_lit 70) (ec60404_4710_1_8399 j D R z m tiny)

private theorem ec60404_4710_1_8419 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_2564) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6670 j D R z m tiny (nat_lit 1048576) (ec60404_4710_1_8399 j D R z m tiny)

private theorem ec60404_4710_1_8420 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add (nat_lit 0) ec60404_4710_1_2595) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8416 j D R z m tiny (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_8424 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4535 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4107 ec60404_4710_1_4535) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4107 ec60404_4710_1_4535 Bool.false Bool.false (ec60404_4710_1_8405 j D R z m tiny)

private theorem ec60404_4710_1_8436 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add (nat_lit 0) ec60404_4710_1_2564) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_2564 (ec60404_4710_1_6668 j D R z m tiny) (ec60404_4710_1_8399 j D R z m tiny)

private theorem ec60404_4710_1_8437 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add (nat_lit 0) ec60404_4710_1_2564) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8436 j D R z m tiny OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec60404_4710_1_8438 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 65535999)) ec60404_4710_1_2604) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_2604 Bool.false (nat_lit 65535999) (ec60404_4710_1_8420 j D R z m tiny)

private theorem ec60404_4710_1_8453 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 392318259830596896661837771165219240341403059795458395340729)) ec60404_4710_1_2590) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_2590 Bool.true (nat_lit 392318259830596896661837771165219240341403059795458395340729) (ec60404_4710_1_8437 j D R z m tiny)

private theorem ec60404_4710_1_8473 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_2643 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2619 ec60404_4710_1_2643) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_2619 ec60404_4710_1_2643 Bool.true Bool.false (ec60404_4710_1_8453 j D R z m tiny)

private theorem ec60404_4710_1_8525 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5461 m) (ec60404_4710_1_5360 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3193 ec60404_4710_1_3181) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7561 j D R z m tiny (ec60404_4710_1_7586 j D R z m tiny)

private theorem ec60404_4710_1_8526 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3193 ec60404_4710_1_3181) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8525 j D R z m tiny (ec60404_4710_1_5408 m)

private theorem ec60404_4710_1_8538 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_4038) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4038 Bool.false (nat_lit 99) (ec60404_4710_1_8526 j D R z m tiny)

private theorem ec60404_4710_1_8600 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_4958 z) (ec60404_4710_1_4946 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2863 ec60404_4710_1_3331) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8184 j D R z m tiny (ec60404_4710_1_7162 j D R z m tiny)

private theorem ec60404_4710_1_8601 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2863 ec60404_4710_1_3331) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8600 j D R z m tiny (ec60404_4710_1_4988 z)

private theorem ec60404_4710_1_8610 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 4294960742399)) ec60404_4710_1_4000) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4000 Bool.false (nat_lit 4294960742399) (ec60404_4710_1_8601 j D R z m tiny)

private theorem ec60404_4710_1_8611 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LE.le Real Real.instLE (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3314 ec60404_4710_1_2898) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7380 j D R z m tiny (ec60404_4710_1_8005 j D R z m tiny)

private theorem ec60404_4710_1_8612 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3314 ec60404_4710_1_2898) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8611 j D R z m tiny (ec60404_4710_1_5268 j D R z)

private theorem ec60404_4710_1_8617 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 18446715926211880550399)) ec60404_4710_1_4002) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4002 Bool.false (nat_lit 18446715926211880550399) (ec60404_4710_1_8612 j D R z m tiny)

private theorem ec60404_4710_1_8623 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4537 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4013 ec60404_4710_1_4537) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4013 ec60404_4710_1_4537 Bool.false Bool.true (ec60404_4710_1_8617 j D R z m tiny)

private theorem ec60404_4710_1_8625 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5444 z m) (ec60404_4710_1_5381 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3042 ec60404_4710_1_3150) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7833 j D R z m tiny (ec60404_4710_1_7634 j D R z m tiny)

private theorem ec60404_4710_1_8626 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3042 ec60404_4710_1_3150) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8625 j D R z m tiny (ec60404_4710_1_5406 z m)

private theorem ec60404_4710_1_8633 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4176 ec60404_4710_1_4219) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7898 j D R z m tiny (ec60404_4710_1_7593 j D R z m tiny)

private theorem ec60404_4710_1_8637 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_3984) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3984 Bool.false (nat_lit 99) (ec60404_4710_1_8626 j D R z m tiny)

private theorem ec60404_4710_1_8646 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4624 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4568 ec60404_4710_1_4624) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4568 ec60404_4710_1_4624 Bool.false Bool.false (ec60404_4710_1_8633 j D R z m tiny)

private theorem ec60404_4710_1_8652 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4047 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3995 ec60404_4710_1_4047) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_3995 ec60404_4710_1_4047 Bool.false Bool.false (ec60404_4710_1_8637 j D R z m tiny)

private theorem ec60404_4710_1_8672 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LE.le Real Real.instLE (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5525 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3103 ec60404_4710_1_3014) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7744 j D R z m tiny (ec60404_4710_1_7842 j D R z m tiny)

private theorem ec60404_4710_1_8673 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3103 ec60404_4710_1_3014) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_8672 j D R z m tiny (ec60404_4710_1_5602 z m tiny ht ht')

private theorem ec60404_4710_1_8680 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_3969) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3969 Bool.false (nat_lit 99) (ec60404_4710_1_8673 j D R z m tiny ht ht')

private theorem ec60404_4710_1_8683 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4201 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3972 ec60404_4710_1_4201) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_3972 ec60404_4710_1_4201 Bool.false Bool.true (ec60404_4710_1_8680 j D R z m tiny ht ht')

private theorem ec60404_4710_1_8689 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5525 z m) (ec60404_4710_1_5444 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2993 ec60404_4710_1_3044) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7877 j D R z m tiny (ec60404_4710_1_7799 j D R z m tiny)

private theorem ec60404_4710_1_8690 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2993 ec60404_4710_1_3044) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8689 j D R z m tiny (ec60404_4710_1_5491 z m)

private theorem ec60404_4710_1_8698 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_3956) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3956 Bool.false (nat_lit 99) (ec60404_4710_1_8690 j D R z m tiny)

private theorem ec60404_4710_1_8722 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2788 ec60404_4710_1_3147) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8222 j D R z m tiny (ec60404_4710_1_7633 j D R z m tiny)

private theorem ec60404_4710_1_8723 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2788 ec60404_4710_1_3147) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8722 j D R z m tiny (ec60404_4710_1_5924 z m)

private theorem ec60404_4710_1_8737 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_3935) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3935 Bool.false (nat_lit 99) (ec60404_4710_1_8723 j D R z m tiny)

private theorem ec60404_4710_1_8763 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2883 ec60404_4710_1_2973) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8050 j D R z m tiny (ec60404_4710_1_7883 j D R z m tiny)

private theorem ec60404_4710_1_8766 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2883 ec60404_4710_1_2973) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_8763 j D R z m tiny (ec60404_4710_1_6008 j D R z m genericMarker)

private theorem ec60404_4710_1_8778 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 18446715926211880550399)) ec60404_4710_1_3916) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3916 Bool.true (nat_lit 18446715926211880550399) (ec60404_4710_1_8766 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_8797 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_3964 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3929 ec60404_4710_1_3964) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_3929 ec60404_4710_1_3964 Bool.true Bool.false (ec60404_4710_1_8778 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_8894 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real ec60404_4710_1_135 ec60404_4710_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2695 ec60404_4710_1_2760) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8324 j D R z m tiny (ec60404_4710_1_8225 j D R z m tiny)

private theorem ec60404_4710_1_8895 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2695 ec60404_4710_1_2760) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8894 j D R z m tiny ec60404_4710_1_83

private theorem ec60404_4710_1_8899 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_3774) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3774 Bool.false (nat_lit 99) (ec60404_4710_1_8895 j D R z m tiny)

private theorem ec60404_4710_1_8906 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real ec60404_4710_1_130 ec60404_4710_1_1001 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2685 ec60404_4710_1_2667) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8298 j D R z m tiny (ec60404_4710_1_8301 j D R z m tiny)

private theorem ec60404_4710_1_8907 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2685 ec60404_4710_1_2667) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8906 j D R z m tiny (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec60404_4710_1_8912 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2825 ec60404_4710_1_2584) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8188 j D R z m tiny (ec60404_4710_1_8419 j D R z m tiny)

private theorem ec60404_4710_1_8913 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_3726) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3726 Bool.false (nat_lit 99) (ec60404_4710_1_8907 j D R z m tiny)

private theorem ec60404_4710_1_8915 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_3944 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3745 ec60404_4710_1_3944) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_3745 ec60404_4710_1_3944 Bool.false Bool.false (ec60404_4710_1_8913 j D R z m tiny)

private theorem ec60404_4710_1_8935 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2701 ec60404_4710_1_2582) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8353 j D R z m tiny (ec60404_4710_1_8418 j D R z m tiny)

private theorem ec60404_4710_1_8936 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2701 ec60404_4710_1_2582) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8935 j D R z m tiny OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_4710_1_8942 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 214748692480)) ec60404_4710_1_3706) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3706 Bool.true (nat_lit 214748692480) (ec60404_4710_1_8936 j D R z m tiny)

private theorem ec60404_4710_1_8949 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4492 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3715 ec60404_4710_1_4492) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_3715 ec60404_4710_1_4492 Bool.true Bool.true (ec60404_4710_1_8942 j D R z m tiny)

private theorem ec60404_4710_1_8973 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4153 ec60404_4710_1_4014) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8062 j D R z m tiny (ec60404_4710_1_8610 j D R z m tiny)

private theorem ec60404_4710_1_8981 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2619 ec60404_4710_1_2643) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8473 j D R z m tiny (ec60404_4710_1_8438 j D R z m tiny)

private theorem ec60404_4710_1_8985 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4596 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3702 ec60404_4710_1_4596) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_3702 ec60404_4710_1_4596 Bool.true Bool.true (ec60404_4710_1_8981 j D R z m tiny)

private theorem ec60404_4710_1_9050 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4225 ec60404_4710_1_3796) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7550 j D R z m tiny (ec60404_4710_1_8899 j D R z m tiny)

private theorem ec60404_4710_1_9052 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4646 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4521 ec60404_4710_1_4646) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4521 ec60404_4710_1_4646 Bool.false Bool.true (ec60404_4710_1_9050 j D R z m tiny)

private theorem ec60404_4710_1_9061 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3995 ec60404_4710_1_4047) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8652 j D R z m tiny (ec60404_4710_1_8538 j D R z m tiny)

private theorem ec60404_4710_1_9064 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4652 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4527 ec60404_4710_1_4652) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4527 ec60404_4710_1_4652 Bool.false Bool.false (ec60404_4710_1_9061 j D R z m tiny)

private theorem ec60404_4710_1_9108 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2876 ec60404_4710_1_3739) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8185 j D R z m tiny (ec60404_4710_1_8912 j D R z m tiny)

private theorem ec60404_4710_1_9109 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2876 ec60404_4710_1_3739) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9108 j D R z m tiny (ec60404_4710_1_4966 z)

private theorem ec60404_4710_1_9110 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 4951752601355148508164154982399)) ec60404_4710_1_4189) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4189 Bool.true (nat_lit 4951752601355148508164154982399) (ec60404_4710_1_9109 j D R z m tiny)

private theorem ec60404_4710_1_9132 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3929 ec60404_4710_1_3964) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_8797 j D R z m genericMarker tiny (ec60404_4710_1_8698 j D R z m tiny)

private theorem ec60404_4710_1_9144 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4107 ec60404_4710_1_4535) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8424 j D R z m tiny (ec60404_4710_1_8973 j D R z m tiny)

private theorem ec60404_4710_1_9154 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3745 ec60404_4710_1_3944) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8915 j D R z m tiny (ec60404_4710_1_8737 j D R z m tiny)

private theorem ec60404_4710_1_9172 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4229 ec60404_4710_1_4436) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7492 j D R z m tiny (ec60404_4710_1_9154 j D R z m tiny)

private theorem ec60404_4710_1_9188 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3972 ec60404_4710_1_4201) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_8683 j D R z m tiny ht ht' (ec60404_4710_1_9110 j D R z m tiny)

private theorem ec60404_4710_1_9224 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3715 ec60404_4710_1_4492) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_8949 j D R z m tiny (ec60404_4710_1_9132 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9232 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4568 ec60404_4710_1_4624) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8646 j D R z m tiny (ec60404_4710_1_9172 j D R z m tiny)

private theorem ec60404_4710_1_9233 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4733 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4736 ec60404_4710_1_4733) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4736 ec60404_4710_1_4733 Bool.false Bool.true (ec60404_4710_1_9232 j D R z m tiny)

private theorem ec60404_4710_1_9235 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4013 ec60404_4710_1_4537) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_8623 j D R z m tiny (ec60404_4710_1_9188 j D R z m tiny ht ht')

private theorem ec60404_4710_1_9239 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4527 ec60404_4710_1_4652) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9064 j D R z m tiny (ec60404_4710_1_9144 j D R z m tiny)

private theorem ec60404_4710_1_9263 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3702 ec60404_4710_1_4596) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_8985 j D R z m tiny (ec60404_4710_1_9224 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9264 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4735 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4659 ec60404_4710_1_4735) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4659 ec60404_4710_1_4735 Bool.true Bool.false (ec60404_4710_1_9263 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9271 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4521 ec60404_4710_1_4646) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_9052 j D R z m tiny (ec60404_4710_1_9235 j D R z m tiny ht ht')

private theorem ec60404_4710_1_9306 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4659 ec60404_4710_1_4735) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9264 j D R z m genericMarker tiny (ec60404_4710_1_9239 j D R z m tiny)

private theorem ec60404_4710_1_9307 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4795 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4781 ec60404_4710_1_4795) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4781 ec60404_4710_1_4795 Bool.true Bool.true (ec60404_4710_1_9306 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9312 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4736 ec60404_4710_1_4733) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_9233 j D R z m tiny (ec60404_4710_1_9271 j D R z m tiny ht ht')

private theorem ec60404_4710_1_9320 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4781 ec60404_4710_1_4795) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_9307 j D R z m genericMarker tiny (ec60404_4710_1_9312 j D R z m tiny ht ht')

private theorem ec60404_4710_1_9321_q847_oai :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4827 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4821 ec60404_4710_1_4827) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4821 ec60404_4710_1_4827 Bool.true Bool.true (ec60404_4710_1_9320 j D R z m genericMarker tiny ht ht')

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9321_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9321_q847_oai
