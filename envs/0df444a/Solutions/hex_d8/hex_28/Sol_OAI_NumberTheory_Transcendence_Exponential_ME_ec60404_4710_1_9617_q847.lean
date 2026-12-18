-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9617_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:09:36.435208+00:00
-- url     : https://prove2.me/submissions/9cfc88ac-afca-4708-962e-e454c749285b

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
import Theorems.hex_c6.hex_16.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9404_q847
import Theorems.hex_17.hex_ec.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9549_q847
import Theorems.hex_33.hex_40.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9610_q847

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

private theorem digits (s : Slots b c) (m : Nat) (hm : m ≤ b) (x : ℝ) (z : ℤ)
    (h : Reps s m x z) :
    |z| < c ∧ (z = 0 → x = 0) := by
  induction s generalizing x z with
  | nil =>
    rw [Reps] at h
    simp [h.1, h.2]
  | cons d y t ih =>
    rw [Reps] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨hsmall, hzero⟩ := ih _ _ h
    constructor
    · calc |z|
        _ ≤ |z - a * d| + |a * d| := by simpa using abs_add_le (z - a * d) (a * d)
        _ < d + (b : ℤ) * d := by
          refine add_lt_add_of_lt_of_le hsmall ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hm)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
        _ = _ := by
          change _ = ((b.succ * d : Nat) : ℤ)
          simp [add_mul, add_comm]
    · intro hz
      rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hsmall
      have : a = 0 := by
        by_contra h
        exact hsmall.not_ge (le_mul_of_one_le_left (by simp) (by have := abs_pos.mpr h; omega))
      simpa [hz, this] using hzero

private theorem decode (e : Env) (x : ℝ) (k : Nat) (h : Word e x k)
    (hk : check e.b e.cap k = true) : x = 0 := by
  obtain ⟨m, z, r, d, hm⟩ := h
  unfold check at hk
  rw [Bool.and_eq_true] at hk
  have hk' : k < e.b.succ * e.cap := Nat.le_of_ble_eq_true hk.1
  have hdiv : e.cap ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hk.2)
  obtain ⟨hz, h⟩ := digits e.slots m
    (Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_right' (hm.trans_lt hk'))) x z r
  have dz : (e.cap : ℤ) ∣ z := by
    simpa using dvd_sub (show (e.cap : ℤ) ∣ (k : ℤ) by exact_mod_cast hdiv) d
  apply h
  by_contra h
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr h)
    (by rcases abs_choice z with e|e <;> simpa [e]))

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

theorem addM (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) :
    Word e (RealTerm.neg (add x y)) (Nat.add k l) := by
  rw [RealTerm.neg, add, neg_add]
  exact addP e _ _ k l h g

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

section
variable (b c : Nat) (slots : Slots b c)

theorem finish (k : Nat) (h : Pass ⟨b, c, slots⟩ k true)
    (d : check b c k = true) : False := by
  obtain ⟨x, r, p⟩ := h
  exact (show 0 < x from p).ne' (decode _ x k r d)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

theorem concludeLE (s : Bool) (h : Pass ⟨b, c, slots⟩ k s) : x ≤ y := by
  by_contra! p
  cases s <;> exact finish b c slots _
    (sum _ _ _ _ true h (mul _ _ true n (ofLT _ _ _ _ _ hy hx p))) d

theorem concludeLT (h : Pass ⟨b, c, slots⟩ k true) : x < y := by
  by_contra! p
  exact finish b c slots _
    (sum _ _ _ true false h (mul _ _ false n (ofLE _ _ _ _ _ hy hx p))) d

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

theorem sub_rule (x y : ℝ) : x - y = x +ₗ (-ₗ y) := sub_eq_add_neg x y

theorem mul_rules (b : Bool) (x y : ℝ) :
    (0 < x → 0 < y → 0 < x * y) ∧
    (0 < x → y < 0 → x * y < 0) ∧
    (x < 0 → 0 < y → x * y < 0) ∧
    (x < 0 → y < 0 → 0 < x * y) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
    (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧
    (0 ≤ x → x ≤ 0 → x * y = 0) ∧
    (0 ≤ y → y ≤ 0 → x * y = 0) ∧
    (0 < x * y → L b (x * y) = L b x +ₗ L b y) ∧
    (x * y < 0 → L b (x * y) = L b x +ₗ L b y) := by
  have h (e : x * y ≠ 0) := L_mul (b := b) (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)

  exact ⟨mul_pos, mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, mul_pos_of_neg_of_neg,
    mul_nonneg, mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
    mul_nonneg_of_nonpos_of_nonpos,
    fun p q => by simp [le_antisymm q p], fun p q => by simp [le_antisymm q p],
    fun p => h p.ne', fun p => h p.ne⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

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

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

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

theorem notLe (a b : ℝ) (h : a ≤ b → False) : b < a := lt_of_not_ge h

theorem reflex (a : ℝ) : a ≤ a := le_refl _
theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge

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

theorem grew (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h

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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWW (a b c : ℝ) (x : a ≤ b) (y : b ≤ c) : a ≤ c := x.trans y
theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y
theorem chainSW (a b c : ℝ) (x : a < b) (y : b ≤ c) : a < c := x.trans_le y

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

section
variable (P : Prop) (a b : ℝ)

theorem revLe (f : P → a ≤ b) (x : b < a) (p : P) : False := x.not_ge (f p)
end

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

theorem liftLe (b : Bool) (x y : ℝ) (h : x ≤ y) (p : 0 < x) : Rules.L b x ≤ Rules.L b y :=
  Rules.compareLe b false false 0 0 x y p h

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Cuts
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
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
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

private theorem ec60404_4710_1_132 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_136 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_146 :
    @AddLeftMono Real (@AddZero.toAdd Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real (@AddCommMonoid.toAddMonoid Real Real.instAddCommMonoid)))) (@Preorder.toLE Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

private theorem ec60404_4710_1_156 :
    ∀ (j : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) b → @Eq Real x y → @Eq Real a b :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_158 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec60404_4710_1_132 (nat_lit 0)

private theorem ec60404_4710_1_165 :
    ∀ (j : Nat), @Eq Real (ec60404_4710_1_133 j) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_169 :
    ∀ (j : Nat) (y a b c : Real), @Eq Real (ec60404_4710_1_133 j) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) c :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_176 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec60404_4710_1_136 (nat_lit 0)

private theorem ec60404_4710_1_178 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec60404_4710_1_51 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec60404_4710_1_51

private theorem ec60404_4710_1_207 :
    ∀ (j : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) c) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_222 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_176 (nat_lit 1)

private theorem ec60404_4710_1_223 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_158 (nat_lit 1)

private theorem ec60404_4710_1_227 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec60404_4710_1_158 (nat_lit 64)

private theorem ec60404_4710_1_235 :
    ∀ (j : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_238 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec60404_4710_1_143 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec60404_4710_1_143) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec60404_4710_1_143

private theorem ec60404_4710_1_239 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec60404_4710_1_220 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec60404_4710_1_220

private theorem ec60404_4710_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec60404_4710_1_220 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_220

private theorem ec60404_4710_1_256 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec60404_4710_1_158 (nat_lit 8)

private theorem ec60404_4710_1_261 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_276 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s ec60404_4710_1_148 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_281 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_299 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1352) ec60404_4710_1_172 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_315 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_148 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_317 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_322 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_323 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s ec60404_4710_1_175 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_328 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec60404_4710_1_175 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_332 :
    @Eq Real ec60404_4710_1_232 ec60404_4710_1_232 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec60404_4710_1_232

private theorem ec60404_4710_1_336 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_348 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s ec60404_4710_1_172 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_349 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_352 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_353 :
    ∀ (j : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j ec60404_4710_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast j) (@Nat.cast Real Real.instNatCast ec60404_4710_1_197)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add j ec60404_4710_1_197

private theorem ec60404_4710_1_360 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 → @LE.le Real Real.instLE ec60404_4710_1_232 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232

private theorem ec60404_4710_1_397 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@Nat.cast Real Real.instNatCast j)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast j)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_239 j hj

private theorem ec60404_4710_1_400 :
    ∀ (y : Real), @LE.le Real Real.instLE ec60404_4710_1_232 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_232 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec60404_4710_1_232

private theorem ec60404_4710_1_408 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s ec60404_4710_1_259 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_412 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_259 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_421 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_422 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_259 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_431 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec60404_4710_1_273 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_432 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_273 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_433 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_472 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_492 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_494 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec60404_4710_1_393

private theorem ec60404_4710_1_504 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_273 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_510 :
    ∀ (y : Real), @LT.lt Real Real.instLT ec60404_4710_1_365 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) y ec60404_4710_1_365) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.grew ec60404_4710_1_365

private theorem ec60404_4710_1_520 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s ec60404_4710_1_273 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_532 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE ec60404_4710_1_373 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec60404_4710_1_373

private theorem ec60404_4710_1_539 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 → @LE.le Real Real.instLE ec60404_4710_1_364 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364

private theorem ec60404_4710_1_547 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_556 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s ec60404_4710_1_474 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_561 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_584 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_474 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_593 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s ec60404_4710_1_449 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_594 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec60404_4710_1_466 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_598 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_474 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_602 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_466 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_611 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s ec60404_4710_1_466 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_613 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_643 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_654 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec60404_4710_1_449 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_659 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_663 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec60404_4710_1_474 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_668 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_675 :
    ∀ (j : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_4710_1_232 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) ec60404_4710_1_232) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) c) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_4710_1_133 j) ec60404_4710_1_232

private theorem ec60404_4710_1_697 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_700 :
    @LE.le Real Real.instLE ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_709 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_222 ec60404_4710_1_232

private theorem ec60404_4710_1_715 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec60404_4710_1_136 (nat_lit 1) (nat_lit 0) ec60404_4710_1_232

private theorem ec60404_4710_1_773 :
    ∀ (j : Nat), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_133 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_365)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_4710_1_133 j) ec60404_4710_1_365

private theorem ec60404_4710_1_804 :
    ∀ (j n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec60404_4710_1_730 j)

private theorem ec60404_4710_1_934 :
    ∀ (j : Nat), @Eq Real (ec60404_4710_1_880 j) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_880 j)

private theorem ec60404_4710_1_936 :
    ∀ (j : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_880 j)

private theorem ec60404_4710_1_997 :
    ∀ (j : Nat), @Eq Real (ec60404_4710_1_960 j) (ec60404_4710_1_960 j) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_960 j)

private theorem ec60404_4710_1_1040 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_510 (ec60404_4710_1_133 j) (ec60404_4710_1_397 j hj).1

private theorem ec60404_4710_1_1105 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_382) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_382 ec60404_4710_1_232 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_197)

private theorem ec60404_4710_1_1276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_980) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_980 ec60404_4710_1_232 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_1329 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_365 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec60404_4710_1_365 ec60404_4710_1_232 Bool.false (nat_lit 1) ec60404_4710_1_252)

private theorem ec60404_4710_1_1480 :
    @LE.le Real Real.instLE ec60404_4710_1_232 ec60404_4710_1_382 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_382 ec60404_4710_1_232 ec60404_4710_1_1105

private theorem ec60404_4710_1_1548 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_148 ec60404_4710_1_1402 :=
  ec60404_4710_1_276 ec60404_4710_1_1402

private theorem ec60404_4710_1_1555 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  ec60404_4710_1_352 ec60404_4710_1_1402

private theorem ec60404_4710_1_1557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  ec60404_4710_1_349 ec60404_4710_1_1402

private theorem ec60404_4710_1_1598 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1600 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) ec60404_4710_1_259 (ec60404_4710_1_1369 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1369 j)

private theorem ec60404_4710_1_1601 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1602 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1607 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1369 j)

private theorem ec60404_4710_1_1608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_214 ec60404_4710_1_1464 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1611 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1612 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1369 j)

private theorem ec60404_4710_1_1613 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1369 j)

private theorem ec60404_4710_1_1615 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 d) :=
  ec60404_4710_1_317 ec60404_4710_1_1429

private theorem ec60404_4710_1_1617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_168 ec60404_4710_1_1421 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1618 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 ec60404_4710_1_172 ec60404_4710_1_1429 :=
  ec60404_4710_1_348 ec60404_4710_1_1429

private theorem ec60404_4710_1_1619 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_172 d) :=
  ec60404_4710_1_261 ec60404_4710_1_1429

private theorem ec60404_4710_1_1621 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_1603 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1603

private theorem ec60404_4710_1_1635 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1614

private theorem ec60404_4710_1_1636 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_1603 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_1603 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1603

private theorem ec60404_4710_1_1645 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1603

private theorem ec60404_4710_1_1649 :
    ∀ (j : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1604 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1604 j) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1604 j) (Nat.add k l) Bool.false :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1604 j)

private theorem ec60404_4710_1_1672 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1614

private theorem ec60404_4710_1_1903 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1904 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_259 (ec60404_4710_1_1678 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1913 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1915 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1927 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1916 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1916 j)

private theorem ec60404_4710_1_1932 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1916 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1916 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1916 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1916 j)

private theorem ec60404_4710_1_1954 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 :=
  ec60404_4710_1_360 ec60404_4710_1_382 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec60404_4710_1_1480

private theorem ec60404_4710_1_1966 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1968 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1972 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1988 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_259 (ec60404_4710_1_1735 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_2013 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2015 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1980 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2047 :
    @LE.le Real Real.instLE ec60404_4710_1_403 ec60404_4710_1_980 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_980 ec60404_4710_1_403 ec60404_4710_1_1276

private theorem ec60404_4710_1_2931 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_2915 j D R) → @LE.le Real Real.instLE x (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2933 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_2915 j D R) → @LE.le Real Real.instLE y (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2934 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2915 j D R) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2940 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2942 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2951 :
    ∀ (j D : Nat) (R x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_2915 j D R) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_2915 j D R)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_2915 j D R)) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_2915 j D R) (nat_lit 1048576)

private theorem ec60404_4710_1_2955 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2989 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_648 :=
  ec60404_4710_1_336 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548

private theorem ec60404_4710_1_3055 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_494 (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_3066 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) ec60404_4710_1_148 ec60404_4710_1_1104 :=
  fun (j : Nat) ↦ ec60404_4710_1_1607 j ec60404_4710_1_148 (ec60404_4710_1_133 j) ec60404_4710_1_1104 (ec60404_4710_1_1600 j)

private theorem ec60404_4710_1_3090 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 ec60404_4710_1_19 ec60404_4710_1_677 :=
  ec60404_4710_1_322 ec60404_4710_1_1429 ec60404_4710_1_19 ec60404_4710_1_1001 ec60404_4710_1_677 ec60404_4710_1_1618

private theorem ec60404_4710_1_3093 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_0 ec60404_4710_1_637 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608

private theorem ec60404_4710_1_3096 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_631 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617

private theorem ec60404_4710_1_3249 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_323 (ec60404_4710_1_3143 j D R)

private theorem ec60404_4710_1_3253 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_281 (ec60404_4710_1_3143 j D R)

private theorem ec60404_4710_1_3256 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_274 (ec60404_4710_1_3143 j D R)

private theorem ec60404_4710_1_3411 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_148 (ec60404_4710_1_1250 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)

private theorem ec60404_4710_1_3516 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_148 (ec60404_4710_1_1043 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)

private theorem ec60404_4710_1_3538 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) d t :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_433 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3543 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_273 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_432 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3544 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_520 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3545 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_273 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_504 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3555 :
    ∀ (j D : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_3542 j D R) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_3542 j D R)

private theorem ec60404_4710_1_3565 :
    ∀ (j D : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_3542 j D R)

private theorem ec60404_4710_1_3652 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 (nat_lit 1)) :=
  ec60404_4710_1_1615 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec60404_4710_1_3090

private theorem ec60404_4710_1_3718 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) ec60404_4710_1_79 ec60404_4710_1_648 :=
  fun (j : Nat) ↦ ec60404_4710_1_1607 j ec60404_4710_1_79 ec60404_4710_1_365 ec60404_4710_1_648 (ec60404_4710_1_3066 j)

private theorem ec60404_4710_1_3946 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_79 (ec60404_4710_1_1013 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)

private theorem ec60404_4710_1_3959 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_79 ec60404_4710_1_776 :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)

private theorem ec60404_4710_1_4298 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2933 j D R ec60404_4710_1_1249 (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2934 j D R)

private theorem ec60404_4710_1_4299 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_1249 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2931 j D R ec60404_4710_1_1249 (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2934 j D R)

private theorem ec60404_4710_1_4391 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) ec60404_4710_1_100 ec60404_4710_1_587 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_263 (ec60404_4710_1_3143 j D R) ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)

private theorem ec60404_4710_1_4497 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_221 ec60404_4710_1_1368 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3538 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)

private theorem ec60404_4710_1_4530 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2025 D R) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2933 j D R (ec60404_4710_1_992 j) (ec60404_4710_1_2025 D R) (ec60404_4710_1_4298 j D R)

private theorem ec60404_4710_1_4597 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ (ec60404_4710_1_2951 j D R (ec60404_4710_1_940 j) (ec60404_4710_1_2931 j D R (ec60404_4710_1_992 j) (ec60404_4710_1_2025 D R) (ec60404_4710_1_4298 j D R))).1

private theorem ec60404_4710_1_4606 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_36 ec60404_4710_1_544 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3538 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R)

private theorem ec60404_4710_1_4703 :
    @LT.lt Real Real.instLT ec60404_4710_1_1091 ec60404_4710_1_357 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (Nat.add ec60404_4710_1_570 ec60404_4710_1_429) ec60404_4710_1_1091 ec60404_4710_1_357 (Nat.mul (nat_lit 10) ec60404_4710_1_465) (Nat.mul (nat_lit 7) ec60404_4710_1_347) (ec60404_4710_1_1635 ec60404_4710_1_1001 ec60404_4710_1_465 (nat_lit 10) (ec60404_4710_1_1598 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1672 ec60404_4710_1_232 ec60404_4710_1_347 (nat_lit 7) (ec60404_4710_1_1611 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1614 ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_570 ec60404_4710_1_429 (ec60404_4710_1_1672 ec60404_4710_1_1001 ec60404_4710_1_486 (nat_lit 100) (ec60404_4710_1_1611 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1635 ec60404_4710_1_232 ec60404_4710_1_279 (nat_lit 70) (ec60404_4710_1_1598 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec60404_4710_1_4710 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 :=
  ec60404_4710_1_315 ec60404_4710_1_1402 ec60404_4710_1_1302 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1551) (ec60404_4710_1_1555 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1551 ec60404_4710_1_713 ec60404_4710_1_957 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1551 ec60404_4710_1_450 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1551 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1551) (ec60404_4710_1_1557 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec60404_4710_1_1551 ec60404_4710_1_403 ec60404_4710_1_980 ec60404_4710_1_482 ec60404_4710_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1551 ec60404_4710_1_232 ec60404_4710_1_329 (nat_lit 2) (ec60404_4710_1_1555 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989)) (ec60404_4710_1_1557 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) ec60404_4710_1_1276))

private theorem ec60404_4710_1_4718 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (Nat.add ec60404_4710_1_696 ec60404_4710_1_1016) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 (nat_lit 0) (ec60404_4710_1_249 ec60404_4710_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1599) (ec60404_4710_1_1601 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1599 ec60404_4710_1_696 ec60404_4710_1_1016 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1599 ec60404_4710_1_462 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_4710_1_1599 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1599) (ec60404_4710_1_1602 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1599 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_506 ec60404_4710_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1599 ec60404_4710_1_232 ec60404_4710_1_280 (nat_lit 69) (ec60404_4710_1_1601 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1599 ec60404_4710_1_1001 ec60404_4710_1_457 (nat_lit 100) (ec60404_4710_1_1602 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec60404_4710_1_4725 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 ec60404_4710_1_4718

private theorem ec60404_4710_1_4749 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec60404_4710_1_1001) :=
  ec60404_4710_1_709 ec60404_4710_1_1001 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec60404_4710_1_299 ec60404_4710_1_1429 ec60404_4710_1_1413 ec60404_4710_1_232 ec60404_4710_1_1059 ec60404_4710_1_320 ec60404_4710_1_650 ec60404_4710_1_3652 (ec60404_4710_1_1645 ec60404_4710_1_1001 ec60404_4710_1_479 (nat_lit 2) (ec60404_4710_1_1619 ec60404_4710_1_19 ec60404_4710_1_1001 ec60404_4710_1_677 ec60404_4710_1_1618)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1603 ec60404_4710_1_1092 ec60404_4710_1_708 Bool.true Bool.true (ec60404_4710_1_1636 ec60404_4710_1_1011 Bool.true (nat_lit 1) (ec60404_4710_1_1621 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_476 ec60404_4710_1_688 (ec60404_4710_1_1645 ec60404_4710_1_232 ec60404_4710_1_314 (nat_lit 69) (ec60404_4710_1_1619 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec60404_4710_1_3090)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1603 ec60404_4710_1_1001 ec60404_4710_1_445 (nat_lit 100) (ec60404_4710_1_1615 ec60404_4710_1_19 ec60404_4710_1_1001 ec60404_4710_1_677 ec60404_4710_1_1618)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec60404_4710_1_1636 ec60404_4710_1_467 Bool.true (nat_lit 37) (ec60404_4710_1_1621 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1603) ec60404_4710_1_3652 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec60404_4710_1_4756 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LE.le Real Real.instLE ec60404_4710_1_232 (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_412 (ec60404_4710_1_1369 j) (ec60404_4710_1_806 ec60404_4710_1_1378) ec60404_4710_1_232 (ec60404_4710_1_133 j) ec60404_4710_1_424 ec60404_4710_1_718 (ec60404_4710_1_1613 j (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3718 j)) (ec60404_4710_1_1612 j ec60404_4710_1_148 (ec60404_4710_1_133 j) ec60404_4710_1_1104 (ec60404_4710_1_1600 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1604 j) ec60404_4710_1_734 ec60404_4710_1_1378 Bool.false Bool.false (ec60404_4710_1_1649 j OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1604 j)) (ec60404_4710_1_1613 j ec60404_4710_1_79 ec60404_4710_1_365 ec60404_4710_1_648 (ec60404_4710_1_3066 j)) ec60404_4710_1_1329) (ec60404_4710_1_1649 j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_4710_1_365 ec60404_4710_1_232) (ec60404_4710_1_133 j) ec60404_4710_1_1014 ec60404_4710_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1604 j) ec60404_4710_1_365 ec60404_4710_1_232 ec60404_4710_1_619 ec60404_4710_1_500 (ec60404_4710_1_1612 j ec60404_4710_1_79 ec60404_4710_1_365 ec60404_4710_1_648 (ec60404_4710_1_3066 j)) (ec60404_4710_1_1612 j (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3718 j))) (ec60404_4710_1_1613 j ec60404_4710_1_148 (ec60404_4710_1_133 j) ec60404_4710_1_1104 (ec60404_4710_1_1600 j)) (ec60404_4710_1_397 j hj).2))

private theorem ec60404_4710_1_4785 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1735 j) (ec60404_4710_1_712 ec60404_4710_1_1814) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1980 j)) (ec60404_4710_1_1972 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2013 j ec60404_4710_1_566 ec60404_4710_1_1814 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j)) ec60404_4710_1_1329) (ec60404_4710_1_2013 j ec60404_4710_1_855 ec60404_4710_1_1381 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_988 j) (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (ec60404_4710_1_1040 j hj)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_1980 j) (ec60404_4710_1_988 j) (ec60404_4710_1_807 j) ec60404_4710_1_718 ec60404_4710_1_1006 (ec60404_4710_1_1972 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_1980 j) (ec60404_4710_1_133 j) ec60404_4710_1_501 ec60404_4710_1_551 ec60404_4710_1_500 (ec60404_4710_1_1968 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (ec60404_4710_1_1972 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j))) (ec60404_4710_1_773 j))))

private theorem ec60404_4710_1_4810 :
    ∀ (j D : Nat) (R : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_328 (ec60404_4710_1_3143 j D R) ec60404_4710_1_1297 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) (nat_lit 0) ec60404_4710_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_3255 j D R)) (ec60404_4710_1_3253 j D R ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_3255 j D R) ec60404_4710_1_703 ec60404_4710_1_969 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_3255 j D R) ec60404_4710_1_410 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_3255 j D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_3255 j D R)) (ec60404_4710_1_3256 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_4391 j D R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_3255 j D R) ec60404_4710_1_379 (ec60404_4710_1_2915 j D R) ec60404_4710_1_416 ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_3255 j D R) ec60404_4710_1_232 ec60404_4710_1_271 (nat_lit 1048576) (ec60404_4710_1_3253 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_4391 j D R))) (ec60404_4710_1_3256 j D R ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)) (ec60404_4710_1_2951 j D R ec60404_4710_1_232 (ec60404_4710_1_2931 j D R ec60404_4710_1_378 ec60404_4710_1_1028 (ec60404_4710_1_4299 j D R))).1))

private theorem ec60404_4710_1_4813 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4810 j D R)

private theorem ec60404_4710_1_4820 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1678 j) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1916 j)) (ec60404_4710_1_1903 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_1932 j ec60404_4710_1_734 ec60404_4710_1_1819 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_4785 j hj)) (ec60404_4710_1_1932 j ec60404_4710_1_855 ec60404_4710_1_1363 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 ec60404_4710_1_1954)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1916 j) (ec60404_4710_1_723 j) (ec60404_4710_1_880 j) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1916 j) (ec60404_4710_1_133 j) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_1903 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_1903 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j))) (ec60404_4710_1_1915 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (ec60404_4710_1_353 j))))

private theorem ec60404_4710_1_4826 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_431 (ec60404_4710_1_3436 j D R) ec60404_4710_1_1914 ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) ec60404_4710_1_616 ec60404_4710_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_3542 j D R) ec60404_4710_1_232 ec60404_4710_1_420 (nat_lit 2097152) (ec60404_4710_1_3545 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_4710_1_4606 j D R))) (ec60404_4710_1_3543 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_3542 j D R) ec60404_4710_1_1158 ec60404_4710_1_1187 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_3542 j D R) ec60404_4710_1_1081 Bool.false (nat_lit 1048575) (ec60404_4710_1_3555 j D R ec60404_4710_1_403 ec60404_4710_1_980 ec60404_4710_1_657 ec60404_4710_1_592 (ec60404_4710_1_3565 j D R ec60404_4710_1_232 ec60404_4710_1_414 (nat_lit 2) (ec60404_4710_1_3543 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_4710_1_4606 j D R))) (ec60404_4710_1_3545 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R)) ec60404_4710_1_2047)) (ec60404_4710_1_3555 j D R ec60404_4710_1_1021 (ec60404_4710_1_2915 j D R) ec60404_4710_1_794 ec60404_4710_1_719 (ec60404_4710_1_3565 j D R ec60404_4710_1_980 ec60404_4710_1_569 (nat_lit 1048576) (ec60404_4710_1_3543 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R))) (ec60404_4710_1_3545 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)) (ec60404_4710_1_2951 j D R ec60404_4710_1_980 (ec60404_4710_1_2933 j D R ec60404_4710_1_378 ec60404_4710_1_1028 (ec60404_4710_1_4299 j D R))).1))

private theorem ec60404_4710_1_4871 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4820 j hj

private theorem ec60404_4710_1_4883 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4785 j hj

private theorem ec60404_4710_1_4890 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LE.le Real Real.instLE ec60404_4710_1_232 (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4756 j hj

private theorem ec60404_4710_1_4895 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_3293 j D R) (ec60404_4710_1_3348 j D R)) ec60404_4710_1_152)) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_4904 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2942 j D R

private theorem ec60404_4710_1_4905 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4813 j D R

private theorem ec60404_4710_1_4909 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3055 j D R

private theorem ec60404_4710_1_4912 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2940 j D R

private theorem ec60404_4710_1_4927 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4826 j D R

private theorem ec60404_4710_1_4929 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2955 j D R

private theorem ec60404_4710_1_4931 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4597 j D R

private theorem ec60404_4710_1_4933 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ (ec60404_4710_1_4895 j D R z genericMarker).1

private theorem ec60404_4710_1_4951 :
    ∀ (z : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_4896 z)

private theorem ec60404_4710_1_4957 :
    ∀ (z : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z)

private theorem ec60404_4710_1_4959 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4928 z) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_4928 z)).2.1

private theorem ec60404_4710_1_4966 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_111 z)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules z).1

private theorem ec60404_4710_1_4970 :
    ∀ (z : Nat), (@LE.le Real Real.instLE (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False) → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_4948 z) ec60404_4710_1_384

private theorem ec60404_4710_1_4971 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_4948 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec60404_4710_1_232) :=
  fun (z : Nat) ↦ ec60404_4710_1_227 (ec60404_4710_1_4948 z) ec60404_4710_1_232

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

private theorem ec60404_4710_1_5014 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5015 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5016 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5032 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_659 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5033 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) d t :=
  fun (z : Nat) ↦ ec60404_4710_1_547 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5034 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_449 (ec60404_4710_1_5029 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_593 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5035 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_643 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5038 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5041 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5042 :
    ∀ (z k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ n) k) s :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5045 :
    ∀ (z k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add k l) (Bool.or s t) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5046 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5055 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_274 (ec60404_4710_1_5047 j D R z)

private theorem ec60404_4710_1_5057 :
    ∀ (z : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → @LE.le Real Real.instLE (ec60404_4710_1_4980 z) ec60404_4710_1_1303) → @LT.lt Real Real.instLT ec60404_4710_1_1303 (ec60404_4710_1_4980 z) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384) (ec60404_4710_1_4980 z) ec60404_4710_1_1303

private theorem ec60404_4710_1_5059 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_323 (ec60404_4710_1_5047 j D R z)

private theorem ec60404_4710_1_5060 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_281 (ec60404_4710_1_5047 j D R z)

private theorem ec60404_4710_1_5061 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1189 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ (nat_lit 9)) ec60404_4710_1_1189) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5042 z ec60404_4710_1_1189 Bool.true (nat_lit 9)

private theorem ec60404_4710_1_5073 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1252 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_937 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_1252 ec60404_4710_1_937) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_4710_1_5045 z ec60404_4710_1_1252 ec60404_4710_1_937 Bool.true Bool.true

private theorem ec60404_4710_1_5091 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ec60404_4710_1_2962 j D R (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ @id (ec60404_4710_1_2962 j D R (ec60404_4710_1_111 z)) (@ec60404_4710_1_178 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R) z (ec60404_4710_1_4933 j D R z genericMarker).2)

private theorem ec60404_4710_1_5103 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 3) (ec60404_4710_1_111 z) (ec60404_4710_1_5091 j D R z genericMarker)

private theorem ec60404_4710_1_5104 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5077488442381442534041195600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5077488442381442534041195600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_546 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)

private theorem ec60404_4710_1_5106 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5077488442381442534041195600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5077488442381442534041195600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) d t :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)

private theorem ec60404_4710_1_5108 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4929 j D R (nat_lit 2) (ec60404_4710_1_111 z) (ec60404_4710_1_5091 j D R z genericMarker)

private theorem ec60404_4710_1_5110 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_546 (ec60404_4710_1_5102 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)

private theorem ec60404_4710_1_5111 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5077488442381442534041195600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5077488442381442534041195600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_546 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)

private theorem ec60404_4710_1_5112 :
    ∀ (z k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) (Nat.add k l) (Bool.or s t) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5113 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5114 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5115 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5116 :
    ∀ (z k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) (Nat.mul (Nat.succ n) k) s :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5117 :
    ∀ (z n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) ec60404_4710_1_232 ec60404_4710_1_722 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_722) :=
  fun (z : Nat) ↦ ec60404_4710_1_5114 z ec60404_4710_1_232 ec60404_4710_1_722

private theorem ec60404_4710_1_5119 :
    ∀ (z : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (ec60404_4710_1_4928 z) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) y) (Nat.add k l) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5105 z) (ec60404_4710_1_4928 z)

private theorem ec60404_4710_1_5121 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4928 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 2) (ec60404_4710_1_4928 z) (ec60404_4710_1_5108 j D R z genericMarker)

private theorem ec60404_4710_1_5122 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4929 j D R (nat_lit 1) (ec60404_4710_1_4928 z) (ec60404_4710_1_5108 j D R z genericMarker)

private theorem ec60404_4710_1_5125 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_298 (ec60404_4710_1_5026 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z)

private theorem ec60404_4710_1_5128 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ (ec60404_4710_1_4984 z).1 (ec60404_4710_1_4912 j D R (ec60404_4710_1_111 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_5103 j D R z genericMarker))

private theorem ec60404_4710_1_5129 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z)) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ (ec60404_4710_1_5013 j D R z (ec60404_4710_1_4896 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4918 j D R) (ec60404_4710_1_4953 z) (ec60404_4710_1_5009 j D R z))).1

private theorem ec60404_4710_1_5130 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_100 (ec60404_4710_1_5024 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_263 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_100 (ec60404_4710_1_4926 j D R) (ec60404_4710_1_5024 j D R z) (ec60404_4710_1_5059 j D R z)

private theorem ec60404_4710_1_5136 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4980 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 0) (ec60404_4710_1_4980 z) (ec60404_4710_1_4929 j D R (nat_lit 0) (ec60404_4710_1_4948 z) (ec60404_4710_1_5122 j D R z genericMarker))

private theorem ec60404_4710_1_5139 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4912 j D R (ec60404_4710_1_4948 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_4904 j D R (nat_lit 1) (ec60404_4710_1_4948 z) (ec60404_4710_1_5122 j D R z genericMarker))

private theorem ec60404_4710_1_5141 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4959 z (ec60404_4710_1_4957 z (ec60404_4710_1_4912 j D R (ec60404_4710_1_4928 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_5121 j D R z genericMarker)))

private theorem ec60404_4710_1_5143 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_188 (ec60404_4710_1_5020 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)

private theorem ec60404_4710_1_5147 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_478 (ec60404_4710_1_5048 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5106 z ec60404_4710_1_478 (ec60404_4710_1_4948 z) (ec60404_4710_1_5048 z) (ec60404_4710_1_5110 z)

private theorem ec60404_4710_1_5150 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_117 (ec60404_4710_1_5003 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z)

private theorem ec60404_4710_1_5151 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 ec60404_4710_1_117) :=
  fun (z : Nat) ↦ ec60404_4710_1_5032 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z)

private theorem ec60404_4710_1_5156 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)) (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_546 ec60404_4710_1_293) :=
  fun (z : Nat) ↦ ec60404_4710_1_5104 z ec60404_4710_1_293 (ec60404_4710_1_4928 z) (ec60404_4710_1_4997 z) (ec60404_4710_1_5147 z)

private theorem ec60404_4710_1_5157 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_293 (ec60404_4710_1_4997 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5106 z ec60404_4710_1_293 (ec60404_4710_1_4928 z) (ec60404_4710_1_4997 z) (ec60404_4710_1_5147 z)

private theorem ec60404_4710_1_5158 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ (nat_lit 20971071)) ec60404_4710_1_809) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5042 z ec60404_4710_1_809 Bool.true (nat_lit 20971071) (ec60404_4710_1_5046 z OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5030 z)) (ec60404_4710_1_5151 z) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_5159 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_215 ec60404_4710_1_1427 :=
  fun (z : Nat) ↦ ec60404_4710_1_5106 z ec60404_4710_1_215 (ec60404_4710_1_4958 z) ec60404_4710_1_1427 (ec60404_4710_1_5157 z)

private theorem ec60404_4710_1_5160 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_58 ec60404_4710_1_683 :=
  fun (z : Nat) ↦ ec60404_4710_1_5106 z ec60404_4710_1_58 ec60404_4710_1_1001 ec60404_4710_1_683 (ec60404_4710_1_5159 z)

private theorem ec60404_4710_1_5161 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_546 (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_4710_1_5104 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5077488442381442534041195600)) (ec60404_4710_1_5160 z)

private theorem ec60404_4710_1_5163 :
    ∀ (z : Nat), @LT.lt Real Real.instLT ec60404_4710_1_393 (ec60404_4710_1_4980 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_859 ec60404_4710_1_645) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5046 z ec60404_4710_1_393 (ec60404_4710_1_4980 z) ec60404_4710_1_859 ec60404_4710_1_645 (ec60404_4710_1_5038 z ec60404_4710_1_232 ec60404_4710_1_756 (nat_lit 2097152) (ec60404_4710_1_5035 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z))) (ec60404_4710_1_5032 z (nat_lit 1) (ec60404_4710_1_4980 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_4710_1_5150 z))

private theorem ec60404_4710_1_5164 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) ec60404_4710_1_2886 Bool.true → @LT.lt Real Real.instLT ec60404_4710_1_1303 (ec60404_4710_1_4980 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_654 (ec60404_4710_1_5029 z) ec60404_4710_1_2886 ec60404_4710_1_1303 (ec60404_4710_1_4980 z) ec60404_4710_1_1379 ec60404_4710_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5030 z) ec60404_4710_1_364 ec60404_4710_1_1069 ec60404_4710_1_812 ec60404_4710_1_986 (ec60404_4710_1_5032 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)) (ec60404_4710_1_5041 z ec60404_4710_1_1001 ec60404_4710_1_904 (nat_lit 64) (ec60404_4710_1_5032 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z)))) (ec60404_4710_1_5035 z (nat_lit 1) (ec60404_4710_1_4980 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_4710_1_5150 z)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_5165 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1748 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_2057 ec60404_4710_1_1748) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_4710_1_5045 z ec60404_4710_1_2057 ec60404_4710_1_1748 Bool.true Bool.true (ec60404_4710_1_5045 z ec60404_4710_1_994 ec60404_4710_1_1466 Bool.false Bool.true (ec60404_4710_1_5042 z ec60404_4710_1_930 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5030 z) ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_810 (nat_lit 0) (ec60404_4710_1_5035 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5030 z)) ec60404_4710_1_700)) (ec60404_4710_1_5042 z ec60404_4710_1_1399 Bool.true (nat_lit 63) (ec60404_4710_1_5046 z ec60404_4710_1_1091 ec60404_4710_1_357 ec60404_4710_1_970 ec60404_4710_1_818 (ec60404_4710_1_5038 z ec60404_4710_1_1001 ec60404_4710_1_911 (nat_lit 10) (ec60404_4710_1_5035 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z))) (ec60404_4710_1_5041 z ec60404_4710_1_232 ec60404_4710_1_748 (nat_lit 7) (ec60404_4710_1_5151 z)) ec60404_4710_1_4703)))

private theorem ec60404_4710_1_5167 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_328 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_1355 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) (nat_lit 0) ec60404_4710_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5058 j D R z)) (ec60404_4710_1_5060 j D R z (nat_lit 1) (ec60404_4710_1_4990 j D R z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5130 j D R z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5058 j D R z) ec60404_4710_1_801 ec60404_4710_1_974 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5058 j D R z) ec60404_4710_1_670 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5058 j D R z) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4926 j D R) (nat_lit 0) ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5058 j D R z)) (ec60404_4710_1_5055 j D R z ec60404_4710_1_100 (ec60404_4710_1_4926 j D R) (ec60404_4710_1_5024 j D R z) (ec60404_4710_1_5059 j D R z)) (ec60404_4710_1_4810 j D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5058 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4926 j D R)) (ec60404_4710_1_4990 j D R z) ec60404_4710_1_557 ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5058 j D R z) (ec60404_4710_1_4926 j D R) ec60404_4710_1_439 (nat_lit 1048576) (ec60404_4710_1_5060 j D R z ec60404_4710_1_100 (ec60404_4710_1_4926 j D R) (ec60404_4710_1_5024 j D R z) (ec60404_4710_1_5059 j D R z))) (ec60404_4710_1_5055 j D R z (nat_lit 1) (ec60404_4710_1_4990 j D R z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5130 j D R z)) (ec60404_4710_1_5013 j D R z (ec60404_4710_1_4926 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4918 j D R) (ec60404_4710_1_4953 z) (ec60404_4710_1_5009 j D R z))).1)))

private theorem ec60404_4710_1_5168 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4970 z (ec60404_4710_1_5057 z (ec60404_4710_1_4971 z (ec60404_4710_1_5139 j D R z genericMarker)) (ec60404_4710_1_5164 z (ec60404_4710_1_5165 z (ec60404_4710_1_5073 z (ec60404_4710_1_5061 z (ec60404_4710_1_5163 z (ec60404_4710_1_4909 j D R (ec60404_4710_1_4980 z) (ec60404_4710_1_4927 j D R) (ec60404_4710_1_5136 j D R z genericMarker)))) (ec60404_4710_1_5158 z)))))

private theorem ec60404_4710_1_5170 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_4896 z) (ec60404_4710_1_4919 z) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4896 z) (ec60404_4710_1_4919 z)) (ec60404_4710_1_4958 z) (ec60404_4710_1_4956 z) (ec60404_4710_1_256 (ec60404_4710_1_4896 z) (ec60404_4710_1_111 z) (ec60404_4710_1_5128 j D R z genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) (Nat.add ec60404_4710_1_1931 ec60404_4710_1_3366) (ec60404_4710_1_4956 z) (ec60404_4710_1_4958 z) (ec60404_4710_1_999 ec60404_4710_1_918) (ec60404_4710_1_702 ec60404_4710_1_215) (ec60404_4710_1_5119 z ec60404_4710_1_1079 ec60404_4710_1_952 ec60404_4710_1_918 (ec60404_4710_1_5156 z) (ec60404_4710_1_5114 z ec60404_4710_1_1001 ec60404_4710_1_858 (nat_lit 8) (ec60404_4710_1_5104 z ec60404_4710_1_58 ec60404_4710_1_1001 ec60404_4710_1_683 (ec60404_4710_1_5159 z)))) (ec60404_4710_1_5111 z ec60404_4710_1_215 (ec60404_4710_1_4958 z) ec60404_4710_1_1427 (ec60404_4710_1_5157 z)) (nat_lit 24) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5112 z ec60404_4710_1_1931 ec60404_4710_1_3366 Bool.true Bool.true (ec60404_4710_1_5112 z ec60404_4710_1_1409 ec60404_4710_1_941 Bool.true Bool.true (ec60404_4710_1_5116 z ec60404_4710_1_1320 Bool.true (nat_lit 1) (ec60404_4710_1_5113 z ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_931 ec60404_4710_1_845 (ec60404_4710_1_5115 z ec60404_4710_1_1001 ec60404_4710_1_829 (nat_lit 100) (ec60404_4710_1_5111 z ec60404_4710_1_58 ec60404_4710_1_1001 ec60404_4710_1_683 (ec60404_4710_1_5159 z))) (ec60404_4710_1_5117 z (nat_lit 70) (ec60404_4710_1_5161 z)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec60404_4710_1_5116 z ec60404_4710_1_875 Bool.true (nat_lit 1269372110595360632340479859) (ec60404_4710_1_5113 z OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5105 z)) (ec60404_4710_1_5161 z) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec60404_4710_1_5112 z ec60404_4710_1_1553 ec60404_4710_1_2816 Bool.false Bool.true (ec60404_4710_1_5116 z ec60404_4710_1_1482 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5105 z) (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_1037 ec60404_4710_1_883 (ec60404_4710_1_5115 z (ec60404_4710_1_4928 z) ec60404_4710_1_977 (nat_lit 43) (ec60404_4710_1_5111 z ec60404_4710_1_293 (ec60404_4710_1_4928 z) (ec60404_4710_1_4997 z) (ec60404_4710_1_5147 z))) (ec60404_4710_1_5104 z ec60404_4710_1_215 (ec60404_4710_1_4958 z) ec60404_4710_1_1427 (ec60404_4710_1_5157 z)) (ec60404_4710_1_4988 z))) (ec60404_4710_1_5112 z ec60404_4710_1_2099 ec60404_4710_1_1509 Bool.true Bool.true (ec60404_4710_1_5116 z ec60404_4710_1_2042 Bool.true (nat_lit 1049) (ec60404_4710_1_5113 z (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_1066 ec60404_4710_1_1383 (ec60404_4710_1_5115 z (ec60404_4710_1_4948 z) ec60404_4710_1_1022 (nat_lit 65536) (ec60404_4710_1_5111 z ec60404_4710_1_478 (ec60404_4710_1_4948 z) (ec60404_4710_1_5048 z) (ec60404_4710_1_5110 z))) (ec60404_4710_1_5119 z ec60404_4710_1_379 ec60404_4710_1_952 ec60404_4710_1_839 (ec60404_4710_1_5156 z) (ec60404_4710_1_5117 z (nat_lit 1048576) (ec60404_4710_1_5161 z))) (ec60404_4710_1_5141 j D R z genericMarker))) (ec60404_4710_1_5116 z ec60404_4710_1_1433 Bool.true (nat_lit 68812799) (ec60404_4710_1_5113 z ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_830 ec60404_4710_1_1008 (ec60404_4710_1_5115 z ec60404_4710_1_232 ec60404_4710_1_793 (nat_lit 18446744073709551616) (ec60404_4710_1_5111 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5077488442381442534041195600)) (ec60404_4710_1_5160 z))) (ec60404_4710_1_5104 z ec60404_4710_1_478 (ec60404_4710_1_4948 z) (ec60404_4710_1_5048 z) (ec60404_4710_1_5110 z)) (ec60404_4710_1_5168 j D R z genericMarker))))))))

private theorem ec60404_4710_1_5171 :
    ∀ (m n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec60404_4710_1_111 m)

private theorem ec60404_4710_1_5173 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4883 j hj

private theorem ec60404_4710_1_5180 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5190 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LE.le Real Real.instLE ec60404_4710_1_232 (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4890 j hj

private theorem ec60404_4710_1_5191 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4871 j hj

private theorem ec60404_4710_1_5209 :
    ∀ (m : Nat) (y a b c : Real), @Eq Real (ec60404_4710_1_111 m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_111 m)

private theorem ec60404_4710_1_5216 :
    ∀ (m : Nat), @Eq Real (ec60404_4710_1_111 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_111 m)

private theorem ec60404_4710_1_5217 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 m)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_532 m).2.2.1

private theorem ec60404_4710_1_5218 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5180 m).1

private theorem ec60404_4710_1_5219 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (ec60404_4710_1_923 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5226 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4931 j D R

private theorem ec60404_4710_1_5227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z)) ec60404_4710_1_152)) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_5233 :
    ∀ (m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_111 m)

private theorem ec60404_4710_1_5236 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec60404_4710_1_923 m) ec60404_4710_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) (@Nat.cast Real Real.instNatCast ec60404_4710_1_197)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec60404_4710_1_923 m) ec60404_4710_1_197

private theorem ec60404_4710_1_5244 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 m) :=
  fun (m : Nat) ↦ (ec60404_4710_1_532 m).2.1 ec60404_4710_1_4710

private theorem ec60404_4710_1_5251 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5227 j D R z m genericMarker).1

private theorem ec60404_4710_1_5252 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5256 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m ec60404_4710_1_525

private theorem ec60404_4710_1_5259 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5167 j D R z

private theorem ec60404_4710_1_5261 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5014 j D R z

private theorem ec60404_4710_1_5262 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5249 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_4710_1_5249 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_4710_1_5249 m)

private theorem ec60404_4710_1_5264 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5015 j D R z

private theorem ec60404_4710_1_5268 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z)) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5129 j D R z

private theorem ec60404_4710_1_5293 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5016 j D R z

private theorem ec60404_4710_1_5295 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5256 m).1

private theorem ec60404_4710_1_5297 :
    ∀ (m : Nat) (y a b c : Real), @Eq Real (ec60404_4710_1_5284 m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5284 m) y) c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5298 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5103 j D R z genericMarker

private theorem ec60404_4710_1_5301 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m (ec60404_4710_1_995 m)

private theorem ec60404_4710_1_5307 :
    ∀ (j m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) (ec60404_4710_1_5235 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_804 j (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5313 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5141 j D R z genericMarker

private theorem ec60404_4710_1_5315 :
    ∀ (m : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5284 m) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5284 m) y) b → @Eq Real x y → @Eq Real a b :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5316 :
    ∀ (j m : Nat), @Eq Real (ec60404_4710_1_5258 j m) (ec60404_4710_1_5258 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5258 j m)

private theorem ec60404_4710_1_5322 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4928 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5121 j D R z genericMarker

private theorem ec60404_4710_1_5324 :
    ∀ (m : Nat), @Eq Real (ec60404_4710_1_5284 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5325 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5170 j D R z genericMarker

private theorem ec60404_4710_1_5326 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5168 j D R z genericMarker

private theorem ec60404_4710_1_5330 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5128 j D R z genericMarker

private theorem ec60404_4710_1_5336 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m)

private theorem ec60404_4710_1_5341 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5301 m).1

private theorem ec60404_4710_1_5342 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))))))))) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5256 m).2.2.2.2

private theorem ec60404_4710_1_5352 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5231 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5231 m)).2.1

private theorem ec60404_4710_1_5356 :
    ∀ (j m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m)))))))))))))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_936 j (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5367 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m (ec60404_4710_1_5213 m)

private theorem ec60404_4710_1_5369 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5367 m).1

private theorem ec60404_4710_1_5376 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LT.lt Real Real.instLT (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)))))))))))))) :=
  fun (z m : Nat) ↦ ec60404_4710_1_4951 z (ec60404_4710_1_5328 m)

private theorem ec60404_4710_1_5377 :
    ∀ (m : Nat), @Eq Real (ec60404_4710_1_5351 m) (ec60404_4710_1_5351 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5351 m)

private theorem ec60404_4710_1_5384 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec60404_4710_1_5350 m)) (ec60404_4710_1_5350 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_4710_1_5350 m)

private theorem ec60404_4710_1_5399 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5350 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_4710_1_5350 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_4710_1_5350 m)

private theorem ec60404_4710_1_5400 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m)

private theorem ec60404_4710_1_5409 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m)

private theorem ec60404_4710_1_5410 :
    ∀ (z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Neg.neg Real Real.instNeg (ec60404_4710_1_5364 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5364 z m)) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec60404_4710_1_5364 z m)

private theorem ec60404_4710_1_5421 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5321 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5321 m)).2.1

private theorem ec60404_4710_1_5432 :
    ∀ (j m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_5358 j m)

private theorem ec60404_4710_1_5437 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5213 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5213 m)).2.1 (ec60404_4710_1_5218 m)

private theorem ec60404_4710_1_5449 :
    ∀ (z m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)))))))))) :=
  fun (z m : Nat) ↦ (ec60404_4710_1_5376 z m).2.2.2.2

private theorem ec60404_4710_1_5464 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5342 m).2.2.2.2.2.2.1

private theorem ec60404_4710_1_5466 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ (ec60404_4710_1_5356 j m).1 (ec60404_4710_1_5191 j hj)

private theorem ec60404_4710_1_5490 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m))) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5301 m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5493 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)

private theorem ec60404_4710_1_5497 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_219 d) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)

private theorem ec60404_4710_1_5507 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_219 d) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)

private theorem ec60404_4710_1_5509 :
    ∀ (j m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j m : Nat) ↦ (ec60404_4710_1_5356 j m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5516 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_466 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_602 (ec60404_4710_1_5498 m)

private theorem ec60404_4710_1_5518 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_613 (ec60404_4710_1_5498 m)

private theorem ec60404_4710_1_5531 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) d t :=
  fun (m : Nat) ↦ ec60404_4710_1_668 (ec60404_4710_1_5498 m)

private theorem ec60404_4710_1_5540 :
    ∀ (j m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5492 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5492 j m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5492 j m) (Nat.add k l) Bool.true :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5492 j m)

private theorem ec60404_4710_1_5541 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) ec60404_4710_1_466 (ec60404_4710_1_5498 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_611 (ec60404_4710_1_5498 m)

private theorem ec60404_4710_1_5542 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) d t :=
  fun (j m : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_5512 j m)

private theorem ec60404_4710_1_5543 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_5512 j m)

private theorem ec60404_4710_1_5545 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5534 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5534 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5534 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5534 m)

private theorem ec60404_4710_1_5547 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) d t :=
  fun (m : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5550 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5551 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_5512 j m)

private theorem ec60404_4710_1_5562 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_259 (ec60404_4710_1_5520 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5563 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_5512 j m)

private theorem ec60404_4710_1_5568 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5570 :
    ∀ (j m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5558 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5558 j m)

private theorem ec60404_4710_1_5581 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5544 m)

private theorem ec60404_4710_1_5585 :
    ∀ (j m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5558 j m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5558 j m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5558 j m) (Nat.add k l) (Bool.or s t) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5558 j m)

private theorem ec60404_4710_1_5592 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5544 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5544 m)

private theorem ec60404_4710_1_5595 :
    ∀ (m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5534 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5534 m) y l → @LE.le Real Real.instLE ec60404_4710_1_232 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5534 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5534 m) ec60404_4710_1_232

private theorem ec60404_4710_1_5603 :
    ∀ (j m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5558 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5558 j m) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5558 j m) (Nat.add k l) Bool.false :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5558 j m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec60404_4710_1_5608 :
    ∀ (j m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5363 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5358 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m)

private theorem ec60404_4710_1_5639 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5224 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5224 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5224 m)).2.1 ((ec60404_4710_1_5342 m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1 ec60404_4710_1_4725)

private theorem ec60404_4710_1_5643 :
    ∀ (j m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5426 j m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5426 j m)))))))))))))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5432 j m (ec60404_4710_1_5426 j m)

private theorem ec60404_4710_1_5646 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_995 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_5244 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5658 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_556 (ec60404_4710_1_5656 j m)

private theorem ec60404_4710_1_5670 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) d t :=
  fun (j m : Nat) ↦ ec60404_4710_1_561 (ec60404_4710_1_5656 j m)

private theorem ec60404_4710_1_5671 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_474 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_598 (ec60404_4710_1_5656 j m)

private theorem ec60404_4710_1_5681 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_474 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_584 (ec60404_4710_1_5656 j m)

private theorem ec60404_4710_1_5690 :
    ∀ (j m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5674 j m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5674 j m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5674 j m) (Nat.add k l) (Bool.or s t) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5674 j m)

private theorem ec60404_4710_1_5693 :
    ∀ (j m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5696 :
    ∀ (j m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5363 j m)) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5703 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5180 m).2 (ec60404_4710_1_5646 m)

private theorem ec60404_4710_1_5717 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_5706 j m)

private theorem ec60404_4710_1_5719 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) d t :=
  fun (j m : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_5706 j m)

private theorem ec60404_4710_1_5723 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_5706 j m)

private theorem ec60404_4710_1_5725 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_5706 j m)

private theorem ec60404_4710_1_5729 :
    ∀ (j m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5715 j m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5715 j m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5715 j m) (Nat.add k l) (Bool.or s t) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5715 j m)

private theorem ec60404_4710_1_5731 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ec60404_4710_1_5023 j D R z (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ @id (ec60404_4710_1_5023 j D R z (ec60404_4710_1_111 m)) (@ec60404_4710_1_178 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z) m (ec60404_4710_1_5251 j D R z m genericMarker).2)

private theorem ec60404_4710_1_5734 :
    ∀ (j m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5715 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5715 j m)

private theorem ec60404_4710_1_5742 :
    ∀ (j m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5715 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5715 j m) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5715 j m) (Nat.add k l) Bool.false :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5715 j m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec60404_4710_1_5801 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) ec60404_4710_1_84 ec60404_4710_1_640 :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) ec60404_4710_1_84 (ec60404_4710_1_5363 j m) ec60404_4710_1_640 (ec60404_4710_1_5493 j m)

private theorem ec60404_4710_1_5804 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5293 j D R z (nat_lit 2) (ec60404_4710_1_111 m) (ec60404_4710_1_5731 j D R z m genericMarker)

private theorem ec60404_4710_1_5814 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_459 d) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)

private theorem ec60404_4710_1_5815 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_459 d) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)

private theorem ec60404_4710_1_5816 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) d t :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)

private theorem ec60404_4710_1_5817 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)

private theorem ec60404_4710_1_5819 :
    ∀ (j m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5811 j m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5811 j m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5811 j m) (Nat.add k l) (Bool.or s t) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5811 j m)

private theorem ec60404_4710_1_5823 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_1001) (ec60404_4710_1_5277 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5209 m ec60404_4710_1_1001 (ec60404_4710_1_5249 m) (ec60404_4710_1_1197 ec60404_4710_1_232) (ec60404_4710_1_5277 m) (ec60404_4710_1_5216 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec60404_4710_1_1001) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec60404_4710_1_1001 (ec60404_4710_1_5249 m) ec60404_4710_1_232 (ec60404_4710_1_5249 m) (ec60404_4710_1_5262 m))

private theorem ec60404_4710_1_5844 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) ec60404_4710_1_350 (ec60404_4710_1_5474 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5531 m ec60404_4710_1_350 ec60404_4710_1_382 (ec60404_4710_1_5474 m) (ec60404_4710_1_5541 m)

private theorem ec60404_4710_1_5853 :
    ∀ (j m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5416 j m) (ec60404_4710_1_5426 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) (ec60404_4710_1_5696 j m)

private theorem ec60404_4710_1_5855 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) ec60404_4710_1_148 (ec60404_4710_1_5488 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5542 j m ec60404_4710_1_148 ec60404_4710_1_1001 (ec60404_4710_1_5488 j m) (ec60404_4710_1_5543 j m)

private theorem ec60404_4710_1_5867 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_148 (ec60404_4710_1_5503 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)

private theorem ec60404_4710_1_5874 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5293 j D R z (nat_lit 1) (ec60404_4710_1_5231 m) (ec60404_4710_1_5804 j D R z m genericMarker)

private theorem ec60404_4710_1_5884 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5261 j D R z (ec60404_4710_1_111 m) (ec60404_4710_1_5259 j D R z) (ec60404_4710_1_5264 j D R z (nat_lit 3) (ec60404_4710_1_111 m) (ec60404_4710_1_5731 j D R z m genericMarker))

private theorem ec60404_4710_1_5892 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5288 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5288 m)) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5903 :
    ∀ (j m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_219 (nat_lit 1)) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5497 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_5801 j m)

private theorem ec60404_4710_1_5924 :
    ∀ (z m : Nat), @Eq Real (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5364 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5387 z m)) (ec60404_4710_1_5219 m)

private theorem ec60404_4710_1_5926 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5295 m (ec60404_4710_1_5884 j D R z m genericMarker) ec60404_4710_1_4718

private theorem ec60404_4710_1_5964 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) ec60404_4710_1_343 (ec60404_4710_1_5438 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5670 j m ec60404_4710_1_343 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5438 j m) (ec60404_4710_1_5658 j m)

private theorem ec60404_4710_1_5974 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5464 m (ec60404_4710_1_5926 j D R z m genericMarker)

private theorem ec60404_4710_1_5977 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) ec60404_4710_1_177 (ec60404_4710_1_5359 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5531 m ec60404_4710_1_177 (ec60404_4710_1_5213 m) (ec60404_4710_1_5359 m) (ec60404_4710_1_5844 m)

private theorem ec60404_4710_1_5994 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) ec60404_4710_1_79 ec60404_4710_1_740 :=
  fun (j m : Nat) ↦ ec60404_4710_1_5542 j m ec60404_4710_1_79 (ec60404_4710_1_5416 j m) ec60404_4710_1_740 (ec60404_4710_1_5855 j m)

private theorem ec60404_4710_1_5997 :
    ∀ (z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5364 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5387 z m)) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) (ec60404_4710_1_5924 z m)

private theorem ec60404_4710_1_6000 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5490 m (ec60404_4710_1_5341 m (ec60404_4710_1_5884 j D R z m genericMarker) (ec60404_4710_1_5244 m))

private theorem ec60404_4710_1_6003 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_79 (ec60404_4710_1_5373 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)

private theorem ec60404_4710_1_6008 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_5382 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5264 j D R z (nat_lit 0) (ec60404_4710_1_5382 m) (ec60404_4710_1_5293 j D R z (nat_lit 0) (ec60404_4710_1_5321 m) (ec60404_4710_1_5874 j D R z m genericMarker))

private theorem ec60404_4710_1_6020 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5352 m (ec60404_4710_1_5336 m (ec60404_4710_1_5261 j D R z (ec60404_4710_1_5231 m) (ec60404_4710_1_5259 j D R z) (ec60404_4710_1_5264 j D R z (nat_lit 2) (ec60404_4710_1_5231 m) (ec60404_4710_1_5804 j D R z m genericMarker))))

private theorem ec60404_4710_1_6021 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) ec60404_4710_1_148 (ec60404_4710_1_5572 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5719 j m ec60404_4710_1_148 (ec60404_4710_1_5347 m) (ec60404_4710_1_5572 j m) (ec60404_4710_1_5725 j m)

private theorem ec60404_4710_1_6022 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5369 m (ec60404_4710_1_5884 j D R z m genericMarker) (ec60404_4710_1_5646 m)

private theorem ec60404_4710_1_6055 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) ec60404_4710_1_89 ec60404_4710_1_609 :=
  fun (m : Nat) ↦ ec60404_4710_1_5531 m ec60404_4710_1_89 (ec60404_4710_1_5284 m) ec60404_4710_1_609 (ec60404_4710_1_5977 m)

private theorem ec60404_4710_1_6064 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5376 z m).1 (ec60404_4710_1_5330 j D R z genericMarker) (ec60404_4710_1_6022 j D R z m genericMarker_1)

private theorem ec60404_4710_1_6073 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5421 m (ec60404_4710_1_5400 m (ec60404_4710_1_5261 j D R z (ec60404_4710_1_5321 m) (ec60404_4710_1_5259 j D R z) (ec60404_4710_1_5264 j D R z (nat_lit 1) (ec60404_4710_1_5321 m) (ec60404_4710_1_5874 j D R z m genericMarker))))

private theorem ec60404_4710_1_6076 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) ec60404_4710_1_219 (ec60404_4710_1_5362 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5670 j m ec60404_4710_1_219 (ec60404_4710_1_960 j) (ec60404_4710_1_5362 j m) (ec60404_4710_1_5964 j m)

private theorem ec60404_4710_1_6129 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5449 z m).2.2.2.2.2.2.1 (ec60404_4710_1_6064 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_6130 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_4710_1_5518 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec60404_4710_1_6055 m)

private theorem ec60404_4710_1_6131 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) ec60404_4710_1_318 (ec60404_4710_1_5701 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5816 j m ec60404_4710_1_318 (ec60404_4710_1_5351 m) (ec60404_4710_1_5701 j m) (ec60404_4710_1_5817 j m)

private theorem ec60404_4710_1_6159 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) ec60404_4710_1_79 (ec60404_4710_1_5495 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5719 j m ec60404_4710_1_79 (ec60404_4710_1_940 j) (ec60404_4710_1_5495 j m) (ec60404_4710_1_6021 j m)

private theorem ec60404_4710_1_6183 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) ec60404_4710_1_84 ec60404_4710_1_640 :=
  fun (j m : Nat) ↦ ec60404_4710_1_5670 j m ec60404_4710_1_84 (ec60404_4710_1_5258 j m) ec60404_4710_1_640 (ec60404_4710_1_6076 j m)

private theorem ec60404_4710_1_6185 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39231885846166754776100481140656256640673403620977088922200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39231885846166754776100481140656256640673403620977088922200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1534 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m)

private theorem ec60404_4710_1_6186 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39231885846166754776100481140656256640673403620977088922200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39231885846166754776100481140656256640673403620977088922200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1534 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m)

private theorem ec60404_4710_1_6188 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m)

private theorem ec60404_4710_1_6189 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39231885846166754776100481140656256640673403620977088922200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39231885846166754776100481140656256640673403620977088922200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m)

private theorem ec60404_4710_1_6190 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6184 j D R z m)

private theorem ec60404_4710_1_6191 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6184 j D R z m)

private theorem ec60404_4710_1_6192 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6184 j D R z m)

private theorem ec60404_4710_1_6193 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6184 j D R z m)

private theorem ec60404_4710_1_6194 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6184 j D R z m)

private theorem ec60404_4710_1_6195 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6184 j D R z m)

private theorem ec60404_4710_1_6196 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6184 j D R z m)

private theorem ec60404_4710_1_6197 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6184 j D R z m)

private theorem ec60404_4710_1_6198 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6184 j D R z m)

private theorem ec60404_4710_1_6214 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) ec60404_4710_1_232 ec60404_4710_1_1585 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_1585) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6198 j D R z m ec60404_4710_1_232 ec60404_4710_1_1585

private theorem ec60404_4710_1_6218 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (ec60404_4710_1_5213 m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5213 m) y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6197 j D R z m (ec60404_4710_1_5213 m)

private theorem ec60404_4710_1_6255 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268406452224100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268406452224100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1394 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)

private theorem ec60404_4710_1_6260 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268406452224100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268406452224100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)

private theorem ec60404_4710_1_6261 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)

private theorem ec60404_4710_1_6263 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268406452224100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268406452224100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1394 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)

private theorem ec60404_4710_1_6265 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6266 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6267 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6269 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6273 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6275 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6277 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6278 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6279 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6280 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6262 j D R z m)

private theorem ec60404_4710_1_6288 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) ec60404_4710_1_232 ec60404_4710_1_1441 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_1441) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6265 j D R z m ec60404_4710_1_232 ec60404_4710_1_1441

private theorem ec60404_4710_1_6290 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) ec60404_4710_1_1001 ec60404_4710_1_1496 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001) (Nat.mul n ec60404_4710_1_1496) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6265 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1496

private theorem ec60404_4710_1_6293 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) ec60404_4710_1_216 (ec60404_4710_1_5473 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5816 j m ec60404_4710_1_216 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5473 j m) (ec60404_4710_1_6131 j m)

private theorem ec60404_4710_1_6344 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1197262141301475670658044678257689099105142062999145200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1197262141301475670658044678257689099105142062999145200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1535 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)

private theorem ec60404_4710_1_6346 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)

private theorem ec60404_4710_1_6348 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1197262141301475670658044678257689099105142062999145200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1197262141301475670658044678257689099105142062999145200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1535 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)

private theorem ec60404_4710_1_6350 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1197262141301475670658044678257689099105142062999145200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1197262141301475670658044678257689099105142062999145200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)

private theorem ec60404_4710_1_6354 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6358 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6363 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6364 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6371 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6372 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6373 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6374 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6375 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6376 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6352 j D R z m)

private theorem ec60404_4710_1_6378 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_1001 ec60404_4710_1_1664 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001) (Nat.mul n ec60404_4710_1_1664) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6372 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1664

private theorem ec60404_4710_1_6380 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_232 ec60404_4710_1_1561 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_1561) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6372 j D R z m ec60404_4710_1_232 ec60404_4710_1_1561

private theorem ec60404_4710_1_6383 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268407815372900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268407815372900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1505 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)

private theorem ec60404_4710_1_6384 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)

private theorem ec60404_4710_1_6387 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268407815372900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268407815372900) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)

private theorem ec60404_4710_1_6388 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z)) ec60404_4710_1_2124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec60404_4710_1_4928 z))) (Nat.mul n ec60404_4710_1_2124) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6376 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_2124

private theorem ec60404_4710_1_6389 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268407815372900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268407815372900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1505 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)

private theorem ec60404_4710_1_6392 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6393 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6394 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6395 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6396 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6397 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6398 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6399 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6400 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6401 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6385 j D R z m)

private theorem ec60404_4710_1_6403 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_1001 ec60404_4710_1_1581 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001) (Nat.mul n ec60404_4710_1_1581) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6395 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1581

private theorem ec60404_4710_1_6404 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_232 ec60404_4710_1_1544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_1544) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6395 j D R z m ec60404_4710_1_232 ec60404_4710_1_1544

private theorem ec60404_4710_1_6405 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (ec60404_4710_1_5426 j m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6373 j D R z m (ec60404_4710_1_5426 j m)

private theorem ec60404_4710_1_6417 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) ec60404_4710_1_106 ec60404_4710_1_564 :=
  fun (j m : Nat) ↦ ec60404_4710_1_5816 j m ec60404_4710_1_106 (ec60404_4710_1_5363 j m) ec60404_4710_1_564 (ec60404_4710_1_6293 j m)

private theorem ec60404_4710_1_6430 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3129968892664491404482545188028885409102936025574677308941300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3129968892664491404482545188028885409102936025574677308941300) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)

private theorem ec60404_4710_1_6431 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)

private theorem ec60404_4710_1_6432 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3129968892664491404482545188028885409102936025574677308941300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3129968892664491404482545188028885409102936025574677308941300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1895 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)

private theorem ec60404_4710_1_6434 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3129968892664491404482545188028885409102936025574677308941300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3129968892664491404482545188028885409102936025574677308941300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1895 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)

private theorem ec60404_4710_1_6436 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6437 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6438 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6439 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6440 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6441 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6442 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6443 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6444 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6445 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6435 j D R z m)

private theorem ec60404_4710_1_6448 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_1001 ec60404_4710_1_1970 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001) (Nat.mul n ec60404_4710_1_1970) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6445 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1970

private theorem ec60404_4710_1_6453 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_232 ec60404_4710_1_1946 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_1946) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6445 j D R z m ec60404_4710_1_232 ec60404_4710_1_1946

private theorem ec60404_4710_1_6464 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z)) ec60404_4710_1_2177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec60404_4710_1_4928 z))) (Nat.mul n ec60404_4710_1_2177) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6444 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_2177

private theorem ec60404_4710_1_6471 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (ec60404_4710_1_5426 j m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6438 j D R z m (ec60404_4710_1_5426 j m)

private theorem ec60404_4710_1_6474 :
    ∀ (j m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_459 (nat_lit 1)) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5814 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec60404_4710_1_6417 j m)

private theorem ec60404_4710_1_6528 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1483 (ec60404_4710_1_6166 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1483 ec60404_4710_1_382 (ec60404_4710_1_6166 j D R z m) (ec60404_4710_1_6188 j D R z m)

private theorem ec60404_4710_1_6602 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_1316 (ec60404_4710_1_6227 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_1316 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6227 j D R z m) (ec60404_4710_1_6261 j D R z m)

private theorem ec60404_4710_1_6674 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1498 (ec60404_4710_1_6292 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1498 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6292 j D R z m) (ec60404_4710_1_6346 j D R z m)

private theorem ec60404_4710_1_6677 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1447 (ec60404_4710_1_6312 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_1447 (ec60404_4710_1_5411 z m) (ec60404_4710_1_6312 j D R z m) (ec60404_4710_1_6384 j D R z m)

private theorem ec60404_4710_1_6680 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1422 (ec60404_4710_1_6138 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1422 (ec60404_4710_1_5257 m) (ec60404_4710_1_6138 j D R z m) (ec60404_4710_1_6528 j D R z m)

private theorem ec60404_4710_1_6686 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_422 (ec60404_4710_1_5520 m) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5544 m)) (ec60404_4710_1_5568 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5581 m ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5218 m)) (ec60404_4710_1_5581 m ec60404_4710_1_855 ec60404_4710_1_1363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)) ec60404_4710_1_1954) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5544 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5284 m) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5544 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_5568 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5568 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m))) (ec60404_4710_1_5550 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (ec60404_4710_1_5236 m))))

private theorem ec60404_4710_1_6687 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5466 j hj m (ec60404_4710_1_6686 m)

private theorem ec60404_4710_1_6691 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5509 j m (ec60404_4710_1_6687 j hj m)

private theorem ec60404_4710_1_6694 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5358 j m) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5608 j m (ec60404_4710_1_6687 j hj m) (ec60404_4710_1_5693 j m)

private theorem ec60404_4710_1_6696 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1793 (ec60404_4710_1_6421 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1793 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6421 j D R z m) (ec60404_4710_1_6431 j D R z m)

private theorem ec60404_4710_1_6703 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_1258 (ec60404_4710_1_6147 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_1258 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6147 j D R z m) (ec60404_4710_1_6602 j D R z m)

private theorem ec60404_4710_1_6711 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m)) (ec60404_4710_1_5213 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1534 ec60404_4710_1_1382) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6185 j D R z m ec60404_4710_1_1382 (ec60404_4710_1_5213 m) (ec60404_4710_1_6115 j D R z m) (ec60404_4710_1_6680 j D R z m)

private theorem ec60404_4710_1_6712 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1382 (ec60404_4710_1_6115 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1382 (ec60404_4710_1_5213 m) (ec60404_4710_1_6115 j D R z m) (ec60404_4710_1_6680 j D R z m)

private theorem ec60404_4710_1_6716 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1434 (ec60404_4710_1_6234 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1434 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6234 j D R z m) (ec60404_4710_1_6674 j D R z m)

private theorem ec60404_4710_1_6718 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1372 (ec60404_4710_1_6253 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_1372 (ec60404_4710_1_5506 z m) (ec60404_4710_1_6253 j D R z m) (ec60404_4710_1_6677 j D R z m)

private theorem ec60404_4710_1_6722 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_1210 (ec60404_4710_1_6119 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_1210 (ec60404_4710_1_5395 m) (ec60404_4710_1_6119 j D R z m) (ec60404_4710_1_6703 j D R z m)

private theorem ec60404_4710_1_6725 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1342 (ec60404_4710_1_6061 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1342 (ec60404_4710_1_5382 m) (ec60404_4710_1_6061 j D R z m) (ec60404_4710_1_6712 j D R z m)

private theorem ec60404_4710_1_6731 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1773 (ec60404_4710_1_6410 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1773 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6410 j D R z m) (ec60404_4710_1_6696 j D R z m)

private theorem ec60404_4710_1_6734 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1393 (ec60404_4710_1_6219 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1393 (ec60404_4710_1_5395 m) (ec60404_4710_1_6219 j D R z m) (ec60404_4710_1_6716 j D R z m)

private theorem ec60404_4710_1_6737 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1312 (ec60404_4710_1_6232 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_1312 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6232 j D R z m) (ec60404_4710_1_6718 j D R z m)

private theorem ec60404_4710_1_6741 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1275 (ec60404_4710_1_6036 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1275 (ec60404_4710_1_5321 m) (ec60404_4710_1_6036 j D R z m) (ec60404_4710_1_6725 j D R z m)

private theorem ec60404_4710_1_6742 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_1168 (ec60404_4710_1_6077 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_1168 (ec60404_4710_1_5231 m) (ec60404_4710_1_6077 j D R z m) (ec60404_4710_1_6722 j D R z m)

private theorem ec60404_4710_1_6753 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1226 (ec60404_4710_1_6016 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1226 (ec60404_4710_1_5231 m) (ec60404_4710_1_6016 j D R z m) (ec60404_4710_1_6741 j D R z m)

private theorem ec60404_4710_1_6756 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1317 (ec60404_4710_1_6172 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1317 (ec60404_4710_1_5382 m) (ec60404_4710_1_6172 j D R z m) (ec60404_4710_1_6734 j D R z m)

private theorem ec60404_4710_1_6759 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_1109 (ec60404_4710_1_6041 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_1109 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6041 j D R z m) (ec60404_4710_1_6742 j D R z m)

private theorem ec60404_4710_1_6763 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1278 (ec60404_4710_1_6171 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_1278 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6171 j D R z m) (ec60404_4710_1_6737 j D R z m)

private theorem ec60404_4710_1_6764 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1693 (ec60404_4710_1_6386 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1693 (ec60404_4710_1_5395 m) (ec60404_4710_1_6386 j D R z m) (ec60404_4710_1_6731 j D R z m)

private theorem ec60404_4710_1_6770 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1169 (ec60404_4710_1_5973 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1169 (ec60404_4710_1_5284 m) (ec60404_4710_1_5973 j D R z m) (ec60404_4710_1_6753 j D R z m)

private theorem ec60404_4710_1_6775 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_1051 (ec60404_4710_1_6028 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_1051 (ec60404_4710_1_4948 z) (ec60404_4710_1_6028 j D R z m) (ec60404_4710_1_6759 j D R z m)

private theorem ec60404_4710_1_6776 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1274 (ec60404_4710_1_6137 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1274 (ec60404_4710_1_5321 m) (ec60404_4710_1_6137 j D R z m) (ec60404_4710_1_6756 j D R z m)

private theorem ec60404_4710_1_6780 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1156 (ec60404_4710_1_5937 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1156 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5937 z m) (ec60404_4710_1_6770 j D R z m)

private theorem ec60404_4710_1_6782 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1220 (ec60404_4710_1_6126 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_1220 (ec60404_4710_1_5395 m) (ec60404_4710_1_6126 j D R z m) (ec60404_4710_1_6763 j D R z m)

private theorem ec60404_4710_1_6788 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1394 ec60404_4710_1_1036) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6263 j D R z m ec60404_4710_1_1036 (ec60404_4710_1_4928 z) (ec60404_4710_1_6004 j D R z m) (ec60404_4710_1_6775 j D R z m)

private theorem ec60404_4710_1_6789 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_1036 (ec60404_4710_1_6004 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_1036 (ec60404_4710_1_4928 z) (ec60404_4710_1_6004 j D R z m) (ec60404_4710_1_6775 j D R z m)

private theorem ec60404_4710_1_6791 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1626 (ec60404_4710_1_6337 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1626 (ec60404_4710_1_5347 m) (ec60404_4710_1_6337 j D R z m) (ec60404_4710_1_6764 j D R z m)

private theorem ec60404_4710_1_6792 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1072 (ec60404_4710_1_5896 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1072 (ec60404_4710_1_4948 z) (ec60404_4710_1_5896 z m) (ec60404_4710_1_6780 j D R z m)

private theorem ec60404_4710_1_6797 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1244 (ec60404_4710_1_6110 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1244 (ec60404_4710_1_5231 m) (ec60404_4710_1_6110 j D R z m) (ec60404_4710_1_6776 j D R z m)

private theorem ec60404_4710_1_6800 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1185 (ec60404_4710_1_6075 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_1185 (ec60404_4710_1_5347 m) (ec60404_4710_1_6075 j D R z m) (ec60404_4710_1_6782 j D R z m)

private theorem ec60404_4710_1_6803 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_1002 (ec60404_4710_1_5875 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_1002 (ec60404_4710_1_4928 z) (ec60404_4710_1_5875 z m) (ec60404_4710_1_6792 j D R z m)

private theorem ec60404_4710_1_6804 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_975 (ec60404_4710_1_5972 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_975 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5972 j z m) (ec60404_4710_1_6789 j D R z m)

private theorem ec60404_4710_1_6811 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_987 (ec60404_4710_1_5838 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_987 (ec60404_4710_1_111 z) (ec60404_4710_1_5838 z m) (ec60404_4710_1_6803 j D R z m)

private theorem ec60404_4710_1_6812 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1177 (ec60404_4710_1_6054 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1177 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6054 j D R z m) (ec60404_4710_1_6797 j D R z m)

private theorem ec60404_4710_1_6813 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_908 (ec60404_4710_1_5946 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_908 ec60404_4710_1_1080 (ec60404_4710_1_5946 j z m) (ec60404_4710_1_6804 j D R z m)

private theorem ec60404_4710_1_6814 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1151 (ec60404_4710_1_6059 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_1151 (ec60404_4710_1_940 j) (ec60404_4710_1_6059 j D R z m) (ec60404_4710_1_6800 j D R z m)

private theorem ec60404_4710_1_6816 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1584 (ec60404_4710_1_6314 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1584 (ec60404_4710_1_940 j) (ec60404_4710_1_6314 j D R z m) (ec60404_4710_1_6791 j D R z m)

private theorem ec60404_4710_1_6817 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5426 j m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5426 j m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5416 j m) (ec60404_4710_1_5426 j m) (ec60404_4710_1_412 (ec60404_4710_1_5706 j m) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5416 j m) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5715 j m)) (ec60404_4710_1_5723 j m (nat_lit 1) (ec60404_4710_1_5416 j m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6159 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec60404_4710_1_5729 j m ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.false (ec60404_4710_1_5742 j m (ec60404_4710_1_940 j) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_5734 j m) (ec60404_4710_1_5717 j m ec60404_4710_1_79 (ec60404_4710_1_940 j) (ec60404_4710_1_5495 j m) (ec60404_4710_1_6021 j m)) (ec60404_4710_1_539 (ec60404_4710_1_940 j) ec60404_4710_1_697 (ec60404_4710_1_400 (ec60404_4710_1_880 j) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_730 j)).2 (ec60404_4710_1_5191 j hj)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec60404_4710_1_5729 j m ec60404_4710_1_855 ec60404_4710_1_1363 Bool.false Bool.false (ec60404_4710_1_5742 j m (ec60404_4710_1_5347 m) (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5734 j m) (ec60404_4710_1_5717 j m ec60404_4710_1_148 (ec60404_4710_1_5347 m) (ec60404_4710_1_5572 j m) (ec60404_4710_1_5725 j m)) (ec60404_4710_1_539 (ec60404_4710_1_5347 m) ec60404_4710_1_697 (ec60404_4710_1_400 (ec60404_4710_1_5284 m) ((ec60404_4710_1_5252 m).2 (ec60404_4710_1_6686 m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5715 j m) (ec60404_4710_1_5430 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5715 j m) (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m) ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_5723 j m ec60404_4710_1_79 (ec60404_4710_1_940 j) (ec60404_4710_1_5495 j m) (ec60404_4710_1_6021 j m)) (ec60404_4710_1_5723 j m ec60404_4710_1_148 (ec60404_4710_1_5347 m) (ec60404_4710_1_5572 j m) (ec60404_4710_1_5725 j m))) (ec60404_4710_1_5717 j m (nat_lit 1) (ec60404_4710_1_5416 j m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6159 j m)) (ec60404_4710_1_6691 j hj m))))) (ec60404_4710_1_5853 j m))

private theorem ec60404_4710_1_6824 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_905 (ec60404_4710_1_5810 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_905 ec60404_4710_1_1080 (ec60404_4710_1_5810 z m) (ec60404_4710_1_6811 j D R z m)

private theorem ec60404_4710_1_6829 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1123 (ec60404_4710_1_6031 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1123 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6031 j z m) (ec60404_4710_1_6812 j D R z m)

private theorem ec60404_4710_1_6830 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_827 (ec60404_4710_1_5897 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_827 (ec60404_4710_1_5332 m) (ec60404_4710_1_5897 j z m) (ec60404_4710_1_6813 j D R z m)

private theorem ec60404_4710_1_6831 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_864 (ec60404_4710_1_5732 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_864 (ec60404_4710_1_5332 m) (ec60404_4710_1_5732 z m) (ec60404_4710_1_6824 j D R z m)

private theorem ec60404_4710_1_6833 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1090 (ec60404_4710_1_6037 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_1090 (ec60404_4710_1_5231 m) (ec60404_4710_1_6037 j D R z m) (ec60404_4710_1_6814 j D R z m)

private theorem ec60404_4710_1_6840 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_792 (ec60404_4710_1_5641 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_792 (ec60404_4710_1_5224 m) (ec60404_4710_1_5641 z m) (ec60404_4710_1_6831 j D R z m)

private theorem ec60404_4710_1_6842 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1540 (ec60404_4710_1_6285 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1540 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6285 j D R z m) (ec60404_4710_1_6816 j D R z m)

private theorem ec60404_4710_1_6844 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_758 (ec60404_4710_1_5834 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_758 (ec60404_4710_1_5361 m) (ec60404_4710_1_5834 j z m) (ec60404_4710_1_6830 j D R z m)

private theorem ec60404_4710_1_6846 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1064 (ec60404_4710_1_6019 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1064 (ec60404_4710_1_4948 z) (ec60404_4710_1_6019 j z m) (ec60404_4710_1_6829 j D R z m)

private theorem ec60404_4710_1_6849 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_1034 (ec60404_4710_1_5985 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_1034 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5985 j D R z m) (ec60404_4710_1_6833 j D R z m)

private theorem ec60404_4710_1_6850 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_674 (ec60404_4710_1_5477 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_674 (ec60404_4710_1_5232 m) (ec60404_4710_1_5477 z m) (ec60404_4710_1_6840 j D R z m)

private theorem ec60404_4710_1_6852 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_580 (ec60404_4710_1_5803 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_580 (ec60404_4710_1_4958 z) (ec60404_4710_1_5803 j z m) (ec60404_4710_1_6844 j D R z m)

private theorem ec60404_4710_1_6855 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_437 (ec60404_4710_1_5311 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_437 (ec60404_4710_1_4896 z) (ec60404_4710_1_5311 m) (ec60404_4710_1_6850 j D R z m)

private theorem ec60404_4710_1_6858 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1535 ec60404_4710_1_1005) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6344 j D R z m ec60404_4710_1_1005 (ec60404_4710_1_4928 z) (ec60404_4710_1_5987 j z m) (ec60404_4710_1_6846 j D R z m)

private theorem ec60404_4710_1_6859 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_1005 (ec60404_4710_1_5987 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_1005 (ec60404_4710_1_4928 z) (ec60404_4710_1_5987 j z m) (ec60404_4710_1_6846 j D R z m)

private theorem ec60404_4710_1_6863 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_964 (ec60404_4710_1_5970 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_964 (ec60404_4710_1_4948 z) (ec60404_4710_1_5970 j D R z m) (ec60404_4710_1_6849 j D R z m)

private theorem ec60404_4710_1_6864 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_516 (ec60404_4710_1_5739 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_516 (ec60404_4710_1_5232 m) (ec60404_4710_1_5739 j z m) (ec60404_4710_1_6852 j D R z m)

private theorem ec60404_4710_1_6865 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_334 ec60404_4710_1_1848 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_334 (ec60404_4710_1_995 m) ec60404_4710_1_1848 (ec60404_4710_1_6855 j D R z m)

private theorem ec60404_4710_1_6866 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1469 (ec60404_4710_1_6240 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1469 (ec60404_4710_1_5361 m) (ec60404_4710_1_6240 j D R z m) (ec60404_4710_1_6842 j D R z m)

private theorem ec60404_4710_1_6871 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_144 ec60404_4710_1_1096 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_144 ec60404_4710_1_1001 ec60404_4710_1_1096 (ec60404_4710_1_6865 j D R z m)

private theorem ec60404_4710_1_6873 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_963 (ec60404_4710_1_5968 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_963 (ec60404_4710_1_111 z) (ec60404_4710_1_5968 j z m) (ec60404_4710_1_6859 j D R z m)

private theorem ec60404_4710_1_6874 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_270 (ec60404_4710_1_5536 j m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_270 (ec60404_4710_1_5463 z m) (ec60404_4710_1_5536 j m) (ec60404_4710_1_6864 j D R z m)

private theorem ec60404_4710_1_6877 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_926 (ec60404_4710_1_5942 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_926 (ec60404_4710_1_4928 z) (ec60404_4710_1_5942 j D R z m) (ec60404_4710_1_6863 j D R z m)

private theorem ec60404_4710_1_6878 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)) (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1505 ec60404_4710_1_926) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6389 j D R z m ec60404_4710_1_926 (ec60404_4710_1_4928 z) (ec60404_4710_1_5942 j D R z m) (ec60404_4710_1_6863 j D R z m)

private theorem ec60404_4710_1_6879 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) ec60404_4710_1_44 ec60404_4710_1_545 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6189 j D R z m ec60404_4710_1_44 ec60404_4710_1_364 ec60404_4710_1_545 (ec60404_4710_1_6871 j D R z m)

private theorem ec60404_4710_1_6882 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_204 ec60404_4710_1_1435 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_204 (ec60404_4710_1_5426 j m) ec60404_4710_1_1435 (ec60404_4710_1_6874 j D R z m)

private theorem ec60404_4710_1_6886 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1534 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6185 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39231885846166754776100481140656256640673403620977088922200)) (ec60404_4710_1_6879 j D R z m)

private theorem ec60404_4710_1_6887 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1439 (ec60404_4710_1_6236 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1439 (ec60404_4710_1_4958 z) (ec60404_4710_1_6236 j D R z m) (ec60404_4710_1_6866 j D R z m)

private theorem ec60404_4710_1_6888 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_900 (ec60404_4710_1_5918 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_900 (ec60404_4710_1_5361 m) (ec60404_4710_1_5918 j z m) (ec60404_4710_1_6873 j D R z m)

private theorem ec60404_4710_1_6891 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_838 (ec60404_4710_1_5895 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_838 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5895 j z m) (ec60404_4710_1_6877 j D R z m)

private theorem ec60404_4710_1_6894 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) ec60404_4710_1_46 ec60404_4710_1_597 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6260 j D R z m ec60404_4710_1_46 ec60404_4710_1_1001 ec60404_4710_1_597 (ec60404_4710_1_6882 j D R z m)

private theorem ec60404_4710_1_6895 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1394 ec60404_4710_1_46) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6263 j D R z m ec60404_4710_1_46 ec60404_4710_1_1001 ec60404_4710_1_597 (ec60404_4710_1_6882 j D R z m)

private theorem ec60404_4710_1_6896 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6184 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_1585) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6214 j D R z m (nat_lit 1048576) (ec60404_4710_1_6886 j D R z m)

private theorem ec60404_4710_1_6899 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_816 (ec60404_4710_1_5876 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_816 (ec60404_4710_1_5224 m) (ec60404_4710_1_5876 j z m) (ec60404_4710_1_6888 j D R z m)

private theorem ec60404_4710_1_6902 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1394 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6263 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5450897460088804465268406452224100)) (ec60404_4710_1_6894 j D R z m)

private theorem ec60404_4710_1_6904 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_784 (ec60404_4710_1_5835 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_784 (ec60404_4710_1_5361 m) (ec60404_4710_1_5835 j z m) (ec60404_4710_1_6891 j D R z m)

private theorem ec60404_4710_1_6905 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1385 (ec60404_4710_1_6226 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1385 (ec60404_4710_1_4896 z) (ec60404_4710_1_6226 j D R z m) (ec60404_4710_1_6887 j D R z m)

private theorem ec60404_4710_1_6911 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_717 (ec60404_4710_1_5836 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_717 (ec60404_4710_1_4958 z) (ec60404_4710_1_5836 j z m) (ec60404_4710_1_6899 j D R z m)

private theorem ec60404_4710_1_6914 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_669 (ec60404_4710_1_5802 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_669 (ec60404_4710_1_4958 z) (ec60404_4710_1_5802 j z m) (ec60404_4710_1_6904 j D R z m)

private theorem ec60404_4710_1_6919 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5232 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1535 ec60404_4710_1_624) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6344 j D R z m ec60404_4710_1_624 (ec60404_4710_1_5232 m) (ec60404_4710_1_5786 j z m) (ec60404_4710_1_6911 j D R z m)

private theorem ec60404_4710_1_6920 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_624 (ec60404_4710_1_5786 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_624 (ec60404_4710_1_5232 m) (ec60404_4710_1_5786 j z m) (ec60404_4710_1_6911 j D R z m)

private theorem ec60404_4710_1_6924 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1335 (ec60404_4710_1_6181 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1335 (ec60404_4710_1_5463 z m) (ec60404_4710_1_6181 j D R z m) (ec60404_4710_1_6905 j D R z m)

private theorem ec60404_4710_1_6925 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_483 (ec60404_4710_1_5741 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_483 (ec60404_4710_1_5232 m) (ec60404_4710_1_5741 j z m) (ec60404_4710_1_6914 j D R z m)

private theorem ec60404_4710_1_6932 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_409 (ec60404_4710_1_5738 j z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_409 (ec60404_4710_1_4896 z) (ec60404_4710_1_5738 j z m) (ec60404_4710_1_6920 j D R z m)

private theorem ec60404_4710_1_6935 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_275 (ec60404_4710_1_5522 j m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_275 (ec60404_4710_1_5463 z m) (ec60404_4710_1_5522 j m) (ec60404_4710_1_6925 j D R z m)

private theorem ec60404_4710_1_6940 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1291 (ec60404_4710_1_6141 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1291 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6141 j D R z m) (ec60404_4710_1_6924 j D R z m)

private theorem ec60404_4710_1_6941 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) (ec60404_4710_1_5426 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1895 ec60404_4710_1_1291) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6434 j D R z m ec60404_4710_1_1291 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6141 j D R z m) (ec60404_4710_1_6924 j D R z m)

private theorem ec60404_4710_1_6942 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_265 (ec60404_4710_1_5526 j m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_265 (ec60404_4710_1_5463 z m) (ec60404_4710_1_5526 j m) (ec60404_4710_1_6932 j D R z m)

private theorem ec60404_4710_1_6943 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_187 ec60404_4710_1_1453 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_187 (ec60404_4710_1_5426 j m) ec60404_4710_1_1453 (ec60404_4710_1_6935 j D R z m)

private theorem ec60404_4710_1_6954 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_147 ec60404_4710_1_1419 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_147 (ec60404_4710_1_5426 j m) ec60404_4710_1_1419 (ec60404_4710_1_6942 j D R z m)

private theorem ec60404_4710_1_6955 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)) (ec60404_4710_1_5426 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1535 ec60404_4710_1_147) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6348 j D R z m ec60404_4710_1_147 (ec60404_4710_1_5426 j m) ec60404_4710_1_1419 (ec60404_4710_1_6942 j D R z m)

private theorem ec60404_4710_1_6956 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) ec60404_4710_1_112 ec60404_4710_1_630 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6387 j D R z m ec60404_4710_1_112 ec60404_4710_1_1001 ec60404_4710_1_630 (ec60404_4710_1_6943 j D R z m)

private theorem ec60404_4710_1_6957 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1505 ec60404_4710_1_112) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6389 j D R z m ec60404_4710_1_112 ec60404_4710_1_1001 ec60404_4710_1_630 (ec60404_4710_1_6943 j D R z m)

private theorem ec60404_4710_1_6963 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1234 (ec60404_4710_1_6084 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1234 (ec60404_4710_1_5411 z m) (ec60404_4710_1_6084 j D R z m) (ec60404_4710_1_6940 j D R z m)

private theorem ec60404_4710_1_6964 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1535 ec60404_4710_1_65) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6348 j D R z m ec60404_4710_1_65 ec60404_4710_1_1001 ec60404_4710_1_605 (ec60404_4710_1_6954 j D R z m)

private theorem ec60404_4710_1_6965 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) ec60404_4710_1_65 ec60404_4710_1_605 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6350 j D R z m ec60404_4710_1_65 ec60404_4710_1_1001 ec60404_4710_1_605 (ec60404_4710_1_6954 j D R z m)

private theorem ec60404_4710_1_6967 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec60404_4710_1_1001) (Nat.mul (nat_lit 8) ec60404_4710_1_1581) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6403 j D R z m (nat_lit 8) (ec60404_4710_1_6957 j D R z m)

private theorem ec60404_4710_1_6968 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1505 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6389 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5450897460088804465268407815372900)) (ec60404_4710_1_6956 j D R z m)

private theorem ec60404_4710_1_6975 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1535 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6348 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1197262141301475670658044678257689099105142062999145200)) (ec60404_4710_1_6965 j D R z m)

private theorem ec60404_4710_1_6979 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1180 (ec60404_4710_1_6039 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1180 (ec60404_4710_1_5506 z m) (ec60404_4710_1_6039 j D R z m) (ec60404_4710_1_6963 j D R z m)

private theorem ec60404_4710_1_6984 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_1561) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6380 j D R z m (nat_lit 1048576) (ec60404_4710_1_6975 j D R z m)

private theorem ec60404_4710_1_6987 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1125 (ec60404_4710_1_5992 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1125 (ec60404_4710_1_5382 m) (ec60404_4710_1_5992 j D R z m) (ec60404_4710_1_6979 j D R z m)

private theorem ec60404_4710_1_6991 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5426 j m) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5416 j m) (ec60404_4710_1_5426 j m) (ec60404_4710_1_422 (ec60404_4710_1_5512 j m) (ec60404_4710_1_712 ec60404_4710_1_1860) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5416 j m) (nat_lit 0) ec60404_4710_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5558 j m)) (ec60404_4710_1_5563 j m ec60404_4710_1_79 (ec60404_4710_1_5416 j m) ec60404_4710_1_740 (ec60404_4710_1_5855 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5585 j m ec60404_4710_1_566 ec60404_4710_1_1860 Bool.false Bool.true (ec60404_4710_1_5603 j m ec60404_4710_1_364 (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_5570 j m) (ec60404_4710_1_5551 j m (nat_lit 1) ec60404_4710_1_364 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_5994 j m)) ec60404_4710_1_697) (ec60404_4710_1_5585 j m ec60404_4710_1_855 ec60404_4710_1_1415 Bool.false Bool.true (ec60404_4710_1_5603 j m ec60404_4710_1_1001 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5570 j m) (ec60404_4710_1_5551 j m ec60404_4710_1_148 ec60404_4710_1_1001 (ec60404_4710_1_5488 j m) (ec60404_4710_1_5543 j m)) ec60404_4710_1_4725) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5558 j m) ec60404_4710_1_1295 (ec60404_4710_1_5416 j m) ec60404_4710_1_1145 ec60404_4710_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5558 j m) ec60404_4710_1_364 ec60404_4710_1_1086 ec60404_4710_1_500 ec60404_4710_1_851 (ec60404_4710_1_5563 j m (nat_lit 1) ec60404_4710_1_364 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_5994 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5558 j m) ec60404_4710_1_1001 ec60404_4710_1_718 (nat_lit 1) (ec60404_4710_1_5563 j m ec60404_4710_1_148 ec60404_4710_1_1001 (ec60404_4710_1_5488 j m) (ec60404_4710_1_5543 j m)))) (ec60404_4710_1_5551 j m ec60404_4710_1_79 (ec60404_4710_1_5416 j m) ec60404_4710_1_740 (ec60404_4710_1_5855 j m)) (ec60404_4710_1_715 (ec60404_4710_1_5363 j m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) (Nat.add ec60404_4710_1_985 ec60404_4710_1_443) ec60404_4710_1_403 (ec60404_4710_1_5363 j m) (Nat.mul (nat_lit 2) ec60404_4710_1_339) (ec60404_4710_1_253 ec60404_4710_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5492 j m) ec60404_4710_1_232 ec60404_4710_1_339 (nat_lit 2) (ec60404_4710_1_5903 j m)) (ec60404_4710_1_5507 j m ec60404_4710_1_84 (ec60404_4710_1_5363 j m) ec60404_4710_1_640 (ec60404_4710_1_5493 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5492 j m) ec60404_4710_1_985 ec60404_4710_1_443 Bool.true Bool.true (ec60404_4710_1_5540 j m ec60404_4710_1_387 (ec60404_4710_1_5363 j m) ec60404_4710_1_419 ec60404_4710_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5492 j m) ec60404_4710_1_232 ec60404_4710_1_262 (nat_lit 3) (ec60404_4710_1_5507 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_5801 j m))) (ec60404_4710_1_5497 j m ec60404_4710_1_84 (ec60404_4710_1_5363 j m) ec60404_4710_1_640 (ec60404_4710_1_5493 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) (Nat.add ec60404_4710_1_1192 ec60404_4710_1_2432) ec60404_4710_1_387 (ec60404_4710_1_5363 j m) (Nat.mul (nat_lit 3) ec60404_4710_1_607) (ec60404_4710_1_523 ec60404_4710_1_106) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5811 j m) ec60404_4710_1_232 ec60404_4710_1_607 (nat_lit 3) (ec60404_4710_1_5815 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec60404_4710_1_6417 j m))) (ec60404_4710_1_5814 j m ec60404_4710_1_106 (ec60404_4710_1_5363 j m) ec60404_4710_1_564 (ec60404_4710_1_6293 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5819 j m ec60404_4710_1_1192 ec60404_4710_1_2432 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5811 j m) ec60404_4710_1_232 (ec60404_4710_1_5405 j m) ec60404_4710_1_639 ec60404_4710_1_860 (ec60404_4710_1_6474 j m) (ec60404_4710_1_5815 j m ec60404_4710_1_216 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5473 j m) (ec60404_4710_1_6131 j m)) (ec60404_4710_1_663 (ec60404_4710_1_5656 j m) (ec60404_4710_1_878 ec60404_4710_1_2366) ec60404_4710_1_232 (ec60404_4710_1_5405 j m) ec60404_4710_1_678 ec60404_4710_1_935 (ec60404_4710_1_5671 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_6183 j m)) (ec60404_4710_1_5681 j m ec60404_4710_1_343 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5438 j m) (ec60404_4710_1_5658 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5690 j m ec60404_4710_1_814 ec60404_4710_1_2366 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5674 j m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5258 j m) (nat_lit 0) ec60404_4710_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5674 j m)) (ec60404_4710_1_5671 j m ec60404_4710_1_84 (ec60404_4710_1_5258 j m) ec60404_4710_1_640 (ec60404_4710_1_6076 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5238 j m) (ec60404_4710_1_5258 j m) ((ec60404_4710_1_235 j (ec60404_4710_1_995 m)).1 (ec60404_4710_1_5173 j hj) (ec60404_4710_1_5244 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5258 j m) (ec60404_4710_1_5238 j m) (ec60404_4710_1_156 j (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_5258 j m) (ec60404_4710_1_5238 j m) (ec60404_4710_1_5316 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5238 j m)) (ec60404_4710_1_238 m))))) (ec60404_4710_1_5690 j m ec60404_4710_1_1184 ec60404_4710_1_1719 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5674 j m) ec60404_4710_1_232 (ec60404_4710_1_960 j) ec60404_4710_1_690 ec60404_4710_1_848 (ec60404_4710_1_5681 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_6183 j m)) (ec60404_4710_1_5671 j m ec60404_4710_1_219 (ec60404_4710_1_960 j) (ec60404_4710_1_5362 j m) (ec60404_4710_1_5964 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec60404_4710_1_232 (ec60404_4710_1_133 j) (ec60404_4710_1_960 j) (ec60404_4710_1_5190 j hj) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_960 j) (ec60404_4710_1_133 j) (ec60404_4710_1_156 j ec60404_4710_1_382 ec60404_4710_1_232 (ec60404_4710_1_960 j) (ec60404_4710_1_133 j) (ec60404_4710_1_997 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_884 j) (ec60404_4710_1_133 j) (ec60404_4710_1_884 j) (ec60404_4710_1_169 j ec60404_4710_1_232 (ec60404_4710_1_884 j) ec60404_4710_1_232 (ec60404_4710_1_884 j) (ec60404_4710_1_165 j) ec60404_4710_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_4710_1_884 j))) (ec60404_4710_1_165 j)) ec60404_4710_1_1105)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5674 j m) (ec60404_4710_1_5392 j m) (ec60404_4710_1_5405 j m) ec60404_4710_1_1215 ec60404_4710_1_914 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5674 j m) (ec60404_4710_1_5258 j m) (ec60404_4710_1_960 j) ec60404_4710_1_787 ec60404_4710_1_856 (ec60404_4710_1_5681 j m ec60404_4710_1_84 (ec60404_4710_1_5258 j m) ec60404_4710_1_640 (ec60404_4710_1_6076 j m)) (ec60404_4710_1_5681 j m ec60404_4710_1_219 (ec60404_4710_1_960 j) (ec60404_4710_1_5362 j m) (ec60404_4710_1_5964 j m))) (ec60404_4710_1_5671 j m ec60404_4710_1_343 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5438 j m) (ec60404_4710_1_5658 j m)) (ec60404_4710_1_156 j (ec60404_4710_1_5284 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5405 j m) (ec60404_4710_1_5392 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_649 j (ec60404_4710_1_5284 m)) (ec60404_4710_1_5405 j m) (ec60404_4710_1_5424 j m) (ec60404_4710_1_169 j (ec60404_4710_1_5284 m) (ec60404_4710_1_884 j) (ec60404_4710_1_5350 m) (ec60404_4710_1_5424 j m) (ec60404_4710_1_165 j) (ec60404_4710_1_5324 m) (ec60404_4710_1_675 j (ec60404_4710_1_5350 m) (ec60404_4710_1_5350 m) (ec60404_4710_1_5384 m))) (ec60404_4710_1_5297 m (ec60404_4710_1_133 j) (ec60404_4710_1_5350 m) (ec60404_4710_1_884 j) (ec60404_4710_1_5424 j m) (ec60404_4710_1_5324 m) (ec60404_4710_1_165 j) (ec60404_4710_1_207 j (ec60404_4710_1_5350 m) ec60404_4710_1_232 (ec60404_4710_1_5350 m) (ec60404_4710_1_5399 m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec60404_4710_1_133 j) (ec60404_4710_1_5213 m) ec60404_4710_1_382 (ec60404_4710_1_5258 j m) (ec60404_4710_1_960 j) (ec60404_4710_1_5316 j m) (ec60404_4710_1_997 j)) (ec60404_4710_1_5236 m))))))) (ec60404_4710_1_5819 j m ec60404_4710_1_1264 ec60404_4710_1_1728 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5811 j m) ec60404_4710_1_403 (ec60404_4710_1_5351 m) ec60404_4710_1_766 ec60404_4710_1_893 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5811 j m) ec60404_4710_1_232 ec60404_4710_1_639 (nat_lit 2) (ec60404_4710_1_6474 j m)) (ec60404_4710_1_5815 j m ec60404_4710_1_318 (ec60404_4710_1_5351 m) (ec60404_4710_1_5701 j m) (ec60404_4710_1_5817 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec60404_4710_1_403 (ec60404_4710_1_5284 m) (ec60404_4710_1_5351 m) (ec60404_4710_1_594 (ec60404_4710_1_5498 m) ec60404_4710_1_2844 ec60404_4710_1_403 (ec60404_4710_1_5284 m) ec60404_4710_1_720 ec60404_4710_1_779 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5534 m) ec60404_4710_1_232 ec60404_4710_1_549 (nat_lit 2) (ec60404_4710_1_5516 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec60404_4710_1_6055 m))) (ec60404_4710_1_5518 m ec60404_4710_1_89 (ec60404_4710_1_5284 m) ec60404_4710_1_609 (ec60404_4710_1_5977 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec60404_4710_1_5545 m ec60404_4710_1_1164 ec60404_4710_1_2383 Bool.false Bool.false (ec60404_4710_1_5595 m (ec60404_4710_1_5213 m) ec60404_4710_1_661 ec60404_4710_1_817 (ec60404_4710_1_6130 m) (ec60404_4710_1_5516 m ec60404_4710_1_177 (ec60404_4710_1_5213 m) (ec60404_4710_1_5359 m) (ec60404_4710_1_5844 m)) (ec60404_4710_1_5703 m)) (ec60404_4710_1_5545 m ec60404_4710_1_1245 ec60404_4710_1_1711 Bool.false Bool.false (ec60404_4710_1_5595 m ec60404_4710_1_382 ec60404_4710_1_661 ec60404_4710_1_887 (ec60404_4710_1_6130 m) (ec60404_4710_1_5516 m ec60404_4710_1_350 ec60404_4710_1_382 (ec60404_4710_1_5474 m) (ec60404_4710_1_5541 m)) ec60404_4710_1_1480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5534 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5284 m) ec60404_4710_1_1319 ec60404_4710_1_732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5534 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_819 ec60404_4710_1_916 (ec60404_4710_1_5518 m ec60404_4710_1_177 (ec60404_4710_1_5213 m) (ec60404_4710_1_5359 m) (ec60404_4710_1_5844 m)) (ec60404_4710_1_5518 m ec60404_4710_1_350 ec60404_4710_1_382 (ec60404_4710_1_5474 m) (ec60404_4710_1_5541 m))) (ec60404_4710_1_5516 m ec60404_4710_1_89 (ec60404_4710_1_5284 m) ec60404_4710_1_609 (ec60404_4710_1_5977 m)) (ec60404_4710_1_5236 m))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5351 m) (ec60404_4710_1_5284 m) (ec60404_4710_1_5315 m ec60404_4710_1_382 ec60404_4710_1_232 (ec60404_4710_1_5351 m) (ec60404_4710_1_5284 m) (ec60404_4710_1_5377 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_5350 m) (ec60404_4710_1_5284 m) (ec60404_4710_1_5350 m) (ec60404_4710_1_5297 m ec60404_4710_1_232 (ec60404_4710_1_5350 m) ec60404_4710_1_232 (ec60404_4710_1_5350 m) (ec60404_4710_1_5324 m) ec60404_4710_1_332 (ec60404_4710_1_5399 m)) (ec60404_4710_1_5324 m)) ec60404_4710_1_1105)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5811 j m) (ec60404_4710_1_5610 j m) (ec60404_4710_1_5363 j m) ec60404_4710_1_1327 ec60404_4710_1_786 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5811 j m) (ec60404_4710_1_5405 j m) (ec60404_4710_1_5351 m) ec60404_4710_1_841 ec60404_4710_1_919 (ec60404_4710_1_5814 j m ec60404_4710_1_216 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5473 j m) (ec60404_4710_1_6131 j m)) (ec60404_4710_1_5814 j m ec60404_4710_1_318 (ec60404_4710_1_5351 m) (ec60404_4710_1_5701 j m) (ec60404_4710_1_5817 j m))) (ec60404_4710_1_5815 j m ec60404_4710_1_106 (ec60404_4710_1_5363 j m) ec60404_4710_1_564 (ec60404_4710_1_6293 j m)) (ec60404_4710_1_5315 m (ec60404_4710_1_880 j) (ec60404_4710_1_723 j) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5610 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_5339 m (ec60404_4710_1_880 j)) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5431 j m) (ec60404_4710_1_5297 m (ec60404_4710_1_880 j) (ec60404_4710_1_5350 m) (ec60404_4710_1_1213 j) (ec60404_4710_1_5431 j m) (ec60404_4710_1_5324 m) (ec60404_4710_1_934 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_4710_1_880 j) (ec60404_4710_1_5350 m) ec60404_4710_1_232 (ec60404_4710_1_5350 m) (ec60404_4710_1_5399 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m) (ec60404_4710_1_1213 j) (ec60404_4710_1_5350 m) (ec60404_4710_1_5431 j m) (ec60404_4710_1_934 j) (ec60404_4710_1_5324 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_4710_1_880 j) ec60404_4710_1_232 (ec60404_4710_1_5350 m) (ec60404_4710_1_5350 m) (ec60404_4710_1_5384 m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec60404_4710_1_5284 m) (ec60404_4710_1_133 j) ec60404_4710_1_382 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5351 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5405 j m)) (ec60404_4710_1_5377 m)) (ec60404_4710_1_353 j))))))) (ec60404_4710_1_5540 j m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5492 j m)) (ec60404_4710_1_5903 j m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))) (ec60404_4710_1_5853 j m)

private theorem ec60404_4710_1_6993 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1085 (ec60404_4710_1_5947 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1085 (ec60404_4710_1_5321 m) (ec60404_4710_1_5947 j D R z m) (ec60404_4710_1_6987 j D R z m)

private theorem ec60404_4710_1_7000 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_1003 (ec60404_4710_1_5922 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_1003 (ec60404_4710_1_5231 m) (ec60404_4710_1_5922 j D R z m) (ec60404_4710_1_6993 j D R z m)

private theorem ec60404_4710_1_7004 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_976 (ec60404_4710_1_5885 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_976 (ec60404_4710_1_111 m) (ec60404_4710_1_5885 j D R z m) (ec60404_4710_1_7000 j D R z m)

private theorem ec60404_4710_1_7005 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5426 j m))) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ (ec60404_4710_1_5643 j m).2.2.2.2.2.2.2.2.2.2.1 ((ec60404_4710_1_5643 j m).1 (ec60404_4710_1_6694 j hj m) (ec60404_4710_1_6991 j hj m))

private theorem ec60404_4710_1_7008 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_885 (ec60404_4710_1_5829 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_885 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5829 j D R z m) (ec60404_4710_1_7004 j D R z m)

private theorem ec60404_4710_1_7013 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_871 (ec60404_4710_1_5791 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_871 (ec60404_4710_1_4948 z) (ec60404_4710_1_5791 j D R z m) (ec60404_4710_1_7008 j D R z m)

private theorem ec60404_4710_1_7018 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1895 ec60404_4710_1_791) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6432 j D R z m ec60404_4710_1_791 (ec60404_4710_1_4928 z) (ec60404_4710_1_5747 j D R z m) (ec60404_4710_1_7013 j D R z m)

private theorem ec60404_4710_1_7019 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_791 (ec60404_4710_1_5747 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_791 (ec60404_4710_1_4928 z) (ec60404_4710_1_5747 j D R z m) (ec60404_4710_1_7013 j D R z m)

private theorem ec60404_4710_1_7022 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_588 (ec60404_4710_1_5699 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_588 (ec60404_4710_1_111 z) (ec60404_4710_1_5699 j D R m) (ec60404_4710_1_7019 j D R z m)

private theorem ec60404_4710_1_7023 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1895 ec60404_4710_1_588) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6434 j D R z m ec60404_4710_1_588 (ec60404_4710_1_111 z) (ec60404_4710_1_5699 j D R m) (ec60404_4710_1_7019 j D R z m)

private theorem ec60404_4710_1_7025 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_458 (ec60404_4710_1_5589 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_458 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5589 m) (ec60404_4710_1_7022 j D R z m)

private theorem ec60404_4710_1_7031 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_316 (ec60404_4710_1_5397 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_316 (ec60404_4710_1_5224 m) (ec60404_4710_1_5397 m) (ec60404_4710_1_7025 j D R z m)

private theorem ec60404_4710_1_7035 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_184 ec60404_4710_1_1454 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_184 (ec60404_4710_1_5232 m) ec60404_4710_1_1454 (ec60404_4710_1_7031 j D R z m)

private theorem ec60404_4710_1_7036 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5232 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1895 ec60404_4710_1_184) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6432 j D R z m ec60404_4710_1_184 (ec60404_4710_1_5232 m) ec60404_4710_1_1454 (ec60404_4710_1_7031 j D R z m)

private theorem ec60404_4710_1_7039 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1895 ec60404_4710_1_20) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6434 j D R z m ec60404_4710_1_20 ec60404_4710_1_1001 ec60404_4710_1_635 (ec60404_4710_1_7035 j D R z m)

private theorem ec60404_4710_1_7040 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) ec60404_4710_1_20 ec60404_4710_1_635 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6430 j D R z m ec60404_4710_1_20 ec60404_4710_1_1001 ec60404_4710_1_635 (ec60404_4710_1_7035 j D R z m)

private theorem ec60404_4710_1_7045 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1895 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6434 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3129968892664491404482545188028885409102936025574677308941300)) (ec60404_4710_1_7040 j D R z m)

private theorem ec60404_4710_1_7049 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_1946) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6453 j D R z m (nat_lit 1048576) (ec60404_4710_1_7045 j D R z m)

private theorem ec60404_4710_1_7062 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_1709 ec60404_4710_1_1625) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6405 j D R z m ec60404_4710_1_379 ec60404_4710_1_1709 ec60404_4710_1_1625 (ec60404_4710_1_6955 j D R z m) (ec60404_4710_1_6984 j D R z m)

private theorem ec60404_4710_1_7069 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ (nat_lit 3276799)) ec60404_4710_1_3711) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6363 j D R z m ec60404_4710_1_3711 Bool.false (nat_lit 3276799) (ec60404_4710_1_6374 j D R z m (ec60404_4710_1_5413 m) (ec60404_4710_1_5361 m) ec60404_4710_1_3128 ec60404_4710_1_2054 (ec60404_4710_1_6354 j D R z m (ec60404_4710_1_5231 m) (ec60404_4710_1_5232 m) ec60404_4710_1_2295 ec60404_4710_1_1884 (ec60404_4710_1_6344 j D R z m ec60404_4710_1_1244 (ec60404_4710_1_5231 m) (ec60404_4710_1_6110 j D R z m) (ec60404_4710_1_6776 j D R z m)) (ec60404_4710_1_6919 j D R z m)) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_900 (ec60404_4710_1_5361 m) (ec60404_4710_1_5918 j z m) (ec60404_4710_1_6873 j D R z m)) (ec60404_4710_1_6000 j D R z m genericMarker))

private theorem ec60404_4710_1_7072 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_1652 ec60404_4710_1_1567) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6394 j D R z m ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_1652 ec60404_4710_1_1567 (ec60404_4710_1_6398 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1563 (nat_lit 100) (ec60404_4710_1_6383 j D R z m ec60404_4710_1_112 ec60404_4710_1_1001 ec60404_4710_1_630 (ec60404_4710_1_6943 j D R z m))) (ec60404_4710_1_6404 j D R z m (nat_lit 70) (ec60404_4710_1_6968 j D R z m))

private theorem ec60404_4710_1_7073 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_1652 ec60404_4710_1_1567) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7072 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_4710_1_7074 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ (nat_lit 3276799)) ec60404_4710_1_3703) Bool.false :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6363 j D R z m ec60404_4710_1_3703 Bool.false (nat_lit 3276799) (ec60404_4710_1_6374 j D R z m (ec60404_4710_1_5454 z m) (ec60404_4710_1_5463 z m) ec60404_4710_1_3229 ec60404_4710_1_1778 (ec60404_4710_1_6354 j D R z m (ec60404_4710_1_4958 z) (ec60404_4710_1_5395 m) ec60404_4710_1_1934 ec60404_4710_1_2413 (ec60404_4710_1_6344 j D R z m ec60404_4710_1_717 (ec60404_4710_1_4958 z) (ec60404_4710_1_5836 j z m) (ec60404_4710_1_6899 j D R z m)) (ec60404_4710_1_6344 j D R z m ec60404_4710_1_1393 (ec60404_4710_1_5395 m) (ec60404_4710_1_6219 j D R z m) (ec60404_4710_1_6716 j D R z m))) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_265 (ec60404_4710_1_5463 z m) (ec60404_4710_1_5526 j m) (ec60404_4710_1_6932 j D R z m)) (ec60404_4710_1_6129 j D R z genericMarker m genericMarker_1))

private theorem ec60404_4710_1_7076 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Real (ec60404_4710_1_5506 z m) (ec60404_4710_1_5411 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2519 ec60404_4710_1_2475) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6442 j D R z m (ec60404_4710_1_5411 z m) (ec60404_4710_1_5506 z m) ec60404_4710_1_2519 ec60404_4710_1_2475 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1234 (ec60404_4710_1_5411 z m) (ec60404_4710_1_6084 j D R z m) (ec60404_4710_1_6940 j D R z m)) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1180 (ec60404_4710_1_5506 z m) (ec60404_4710_1_6039 j D R z m) (ec60404_4710_1_6963 j D R z m))

private theorem ec60404_4710_1_7077 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2519 ec60404_4710_1_2475) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7076 j D R z m (ec60404_4710_1_5410 z m)

private theorem ec60404_4710_1_7086 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_2748 ec60404_4710_1_3364) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_2748 ec60404_4710_1_3364 Bool.true Bool.true (ec60404_4710_1_6196 j D R z m ec60404_4710_1_2688 Bool.true (nat_lit 1073741823) (ec60404_4710_1_6190 j D R z m ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_1768 ec60404_4710_1_1634 (ec60404_4710_1_6194 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1695 (nat_lit 100) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_144 ec60404_4710_1_1001 ec60404_4710_1_1096 (ec60404_4710_1_6865 j D R z m))) (ec60404_4710_1_6214 j D R z m (nat_lit 70) (ec60404_4710_1_6886 j D R z m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3337 Bool.true (nat_lit 461168601842738790399) (ec60404_4710_1_6190 j D R z m (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) ec60404_4710_1_2181 ec60404_4710_1_2376 (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1156 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5937 z m) (ec60404_4710_1_6770 j D R z m)) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_1342 (ec60404_4710_1_5382 m) (ec60404_4710_1_6061 j D R z m) (ec60404_4710_1_6712 j D R z m)) (ec60404_4710_1_6008 j D R z m genericMarker)))

private theorem ec60404_4710_1_7091 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_4363 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3724 ec60404_4710_1_4363) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_3724 ec60404_4710_1_4363 Bool.false Bool.true (ec60404_4710_1_7069 j D R z m genericMarker)

private theorem ec60404_4710_1_7092 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_1000 j) (ec60404_4710_1_5237 j D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2772 ec60404_4710_1_2104) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6441 j D R z m (ec60404_4710_1_1000 j) (ec60404_4710_1_5237 j D R) ec60404_4710_1_2772 ec60404_4710_1_2104 (ec60404_4710_1_6444 j D R z m (ec60404_4710_1_940 j) ec60404_4710_1_2729 (nat_lit 1048576) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1584 (ec60404_4710_1_940 j) (ec60404_4710_1_6314 j D R z m) (ec60404_4710_1_6791 j D R z m))) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_458 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5589 m) (ec60404_4710_1_7022 j D R z m))

private theorem ec60404_4710_1_7093 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2772 ec60404_4710_1_2104) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7092 j D R z m (ec60404_4710_1_5226 j D R)

private theorem ec60404_4710_1_7094 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.mul (Nat.succ (nat_lit 4456447)) ec60404_4710_1_2609) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6401 j D R z m ec60404_4710_1_2609 Bool.true (nat_lit 4456447) (ec60404_4710_1_7073 j D R z m)

private theorem ec60404_4710_1_7095 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_3676 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3717 ec60404_4710_1_3676) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_3717 ec60404_4710_1_3676 Bool.false Bool.true (ec60404_4710_1_7074 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_7104 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_1722 ec60404_4710_1_1642) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6358 j D R z m ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_1722 ec60404_4710_1_1642 (ec60404_4710_1_6376 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1651 (nat_lit 100) (ec60404_4710_1_6344 j D R z m ec60404_4710_1_65 ec60404_4710_1_1001 ec60404_4710_1_605 (ec60404_4710_1_6954 j D R z m))) (ec60404_4710_1_6380 j D R z m (nat_lit 70) (ec60404_4710_1_6975 j D R z m))

private theorem ec60404_4710_1_7105 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_1722 ec60404_4710_1_1642) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7104 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_4710_1_7108 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 8566446489599)) ec60404_4710_1_3570) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3570 Bool.false (nat_lit 8566446489599) (ec60404_4710_1_7077 j D R z m)

private theorem ec60404_4710_1_7113 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Real (ec60404_4710_1_5463 z m) (ec60404_4710_1_5454 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3060 ec60404_4710_1_1717) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6400 j D R z m (ec60404_4710_1_5454 z m) (ec60404_4710_1_5463 z m) ec60404_4710_1_3060 ec60404_4710_1_1717 (ec60404_4710_1_6392 j D R z m (ec60404_4710_1_4958 z) (ec60404_4710_1_5395 m) ec60404_4710_1_1840 ec60404_4710_1_2247 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_669 (ec60404_4710_1_4958 z) (ec60404_4710_1_5802 j z m) (ec60404_4710_1_6904 j D R z m)) (ec60404_4710_1_6383 j D R z m ec60404_4710_1_1220 (ec60404_4710_1_5395 m) (ec60404_4710_1_6126 j D R z m) (ec60404_4710_1_6763 j D R z m))) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_275 (ec60404_4710_1_5463 z m) (ec60404_4710_1_5522 j m) (ec60404_4710_1_6925 j D R z m))

private theorem ec60404_4710_1_7116 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_3469 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2641 ec60404_4710_1_3469) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_2641 ec60404_4710_1_3469 Bool.true Bool.false (ec60404_4710_1_7094 j D R z m)

private theorem ec60404_4710_1_7120 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 8169724)) ec60404_4710_1_3547) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3547 Bool.false (nat_lit 8169724) (ec60404_4710_1_7093 j D R z m)

private theorem ec60404_4710_1_7121 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3060 ec60404_4710_1_1717) Bool.false :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7113 j D R z m (ec60404_4710_1_6129 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_7123 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ (nat_lit 163842)) ec60404_4710_1_2660) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6363 j D R z m ec60404_4710_1_2660 Bool.true (nat_lit 163842) (ec60404_4710_1_7105 j D R z m)

private theorem ec60404_4710_1_7130 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_3707 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3596 ec60404_4710_1_3707) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3596 ec60404_4710_1_3707 Bool.false Bool.false (ec60404_4710_1_7108 j D R z m)

private theorem ec60404_4710_1_7135 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3598) Bool.false :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6401 j D R z m ec60404_4710_1_3598 Bool.false (nat_lit 26214399) (ec60404_4710_1_7121 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_7136 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5463 z m) (ec60404_4710_1_5695 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_1772 ec60404_4710_1_3144) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6358 j D R z m (ec60404_4710_1_5463 z m) (ec60404_4710_1_5695 j m) ec60404_4710_1_1772 ec60404_4710_1_3144 (ec60404_4710_1_6344 j D R z m ec60404_4710_1_265 (ec60404_4710_1_5463 z m) (ec60404_4710_1_5526 j m) (ec60404_4710_1_6932 j D R z m)) (ec60404_4710_1_6373 j D R z m (ec60404_4710_1_5654 j m) ec60404_4710_1_1059 ec60404_4710_1_2425 ec60404_4710_1_1689 (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1434 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6234 j D R z m) (ec60404_4710_1_6674 j D R z m)) (ec60404_4710_1_6378 j D R z m (nat_lit 2) (ec60404_4710_1_6964 j D R z m)))

private theorem ec60404_4710_1_7142 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2634 ec60404_4710_1_2269) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6441 j D R z m (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) ec60404_4710_1_2634 ec60404_4710_1_2269 (ec60404_4710_1_6444 j D R z m (ec60404_4710_1_4896 z) ec60404_4710_1_2611 (nat_lit 1048576) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1385 (ec60404_4710_1_4896 z) (ec60404_4710_1_6226 j D R z m) (ec60404_4710_1_6887 j D R z m))) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_885 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5829 j D R z m) (ec60404_4710_1_7004 j D R z m))

private theorem ec60404_4710_1_7143 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2634 ec60404_4710_1_2269) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7142 j D R z m (ec60404_4710_1_5268 j D R z)

private theorem ec60404_4710_1_7144 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Real (ec60404_4710_1_5361 m) (ec60404_4710_1_5413 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2956 ec60404_4710_1_1899) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6400 j D R z m (ec60404_4710_1_5413 m) (ec60404_4710_1_5361 m) ec60404_4710_1_2956 ec60404_4710_1_1899 (ec60404_4710_1_6392 j D R z m (ec60404_4710_1_5231 m) (ec60404_4710_1_5232 m) ec60404_4710_1_2129 ec60404_4710_1_1760 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_1090 (ec60404_4710_1_5231 m) (ec60404_4710_1_6037 j D R z m) (ec60404_4710_1_6814 j D R z m)) (ec60404_4710_1_6383 j D R z m ec60404_4710_1_483 (ec60404_4710_1_5232 m) (ec60404_4710_1_5741 j z m) (ec60404_4710_1_6914 j D R z m))) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_784 (ec60404_4710_1_5361 m) (ec60404_4710_1_5835 j z m) (ec60404_4710_1_6891 j D R z m))

private theorem ec60404_4710_1_7153 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2956 ec60404_4710_1_1899) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7144 j D R z m (ec60404_4710_1_6000 j D R z m genericMarker)

private theorem ec60404_4710_1_7157 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Real (ec60404_4710_1_4958 z) (ec60404_4710_1_4946 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2252 ec60404_4710_1_2621) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6442 j D R z m (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_2252 ec60404_4710_1_2621 (ec60404_4710_1_6464 j D R z m (nat_lit 43) (ec60404_4710_1_7018 j D R z m)) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1439 (ec60404_4710_1_4958 z) (ec60404_4710_1_6236 j D R z m) (ec60404_4710_1_6866 j D R z m))

private theorem ec60404_4710_1_7158 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2252 ec60404_4710_1_2621) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7157 j D R z m (ec60404_4710_1_4988 z)

private theorem ec60404_4710_1_7159 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5532 j m) (ec60404_4710_1_5471 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2509 ec60404_4710_1_2650) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6358 j D R z m (ec60404_4710_1_5532 j m) (ec60404_4710_1_5471 j m) ec60404_4710_1_2509 ec60404_4710_1_2650 (ec60404_4710_1_6376 j D R z m (ec60404_4710_1_5481 j m) ec60404_4710_1_2497 (nat_lit 65536) (ec60404_4710_1_6344 j D R z m ec60404_4710_1_1498 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6292 j D R z m) (ec60404_4710_1_6346 j D R z m))) (ec60404_4710_1_7062 j D R z m)

private theorem ec60404_4710_1_7170 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 36792607515766004121599)) ec60404_4710_1_3561) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3561 Bool.false (nat_lit 36792607515766004121599) (ec60404_4710_1_7143 j D R z m)

private theorem ec60404_4710_1_7176 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3591) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6401 j D R z m ec60404_4710_1_3591 Bool.false (nat_lit 26214399) (ec60404_4710_1_7153 j D R z m genericMarker)

private theorem ec60404_4710_1_7184 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 8566446489599)) ec60404_4710_1_3517) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3517 Bool.false (nat_lit 8566446489599) (ec60404_4710_1_7158 j D R z m)

private theorem ec60404_4710_1_7186 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_2207 ec60404_4710_1_2930) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6275 j D R z m (ec60404_4710_1_5654 j m) (ec60404_4710_1_5686 j m) ec60404_4710_1_2207 ec60404_4710_1_2930 (ec60404_4710_1_6255 j D R z m ec60404_4710_1_1258 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6147 j D R z m) (ec60404_4710_1_6602 j D R z m)) (ec60404_4710_1_6280 j D R z m (ec60404_4710_1_5426 j m) (ec60404_4710_1_5481 j m) ec60404_4710_1_1528 ec60404_4710_1_2244 (ec60404_4710_1_6263 j D R z m ec60404_4710_1_204 (ec60404_4710_1_5426 j m) ec60404_4710_1_1435 (ec60404_4710_1_6874 j D R z m)) (ec60404_4710_1_6263 j D R z m ec60404_4710_1_1316 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6227 j D R z m) (ec60404_4710_1_6261 j D R z m))) (ec60404_4710_1_7005 j hj m)

private theorem ec60404_4710_1_7189 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (Nat.add (Nat.add ec60404_4710_1_4775 ec60404_4710_1_4797) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_2330) ec60404_4710_1_2566)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) (Nat.add ec60404_4710_1_4775 ec60404_4710_1_4797) s → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (ec60404_4710_1_5245 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m) (Nat.add ec60404_4710_1_4775 ec60404_4710_1_4797) (ec60404_4710_1_5426 j m) (ec60404_4710_1_5245 m) ec60404_4710_1_2566 (Nat.mul (nat_lit 256) ec60404_4710_1_2330) (ec60404_4710_1_6941 j D R z m) (ec60404_4710_1_6444 j D R z m (ec60404_4710_1_111 m) ec60404_4710_1_2330 (nat_lit 256) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_976 (ec60404_4710_1_111 m) (ec60404_4710_1_5885 j D R z m) (ec60404_4710_1_7000 j D R z m)))

private theorem ec60404_4710_1_7190 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (Nat.add (Nat.add ec60404_4710_1_4775 ec60404_4710_1_4797) (Nat.mul (Nat.succ (nat_lit 358399)) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_2330) ec60404_4710_1_2566)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) (Nat.add ec60404_4710_1_4775 ec60404_4710_1_4797) s → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (ec60404_4710_1_5245 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7189 j D R z m (nat_lit 358399)

private theorem ec60404_4710_1_7191 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) (Nat.add ec60404_4710_1_4775 ec60404_4710_1_4797) s → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (ec60404_4710_1_5245 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7190 j D R z m (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_7192 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_1895 (ec60404_4710_1_6427 j D R z m)) (Nat.add ec60404_4710_1_4775 ec60404_4710_1_4797) Bool.true → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (ec60404_4710_1_5245 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7191 j D R z m Bool.true

private theorem ec60404_4710_1_7193 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_3779 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3579 ec60404_4710_1_3779) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3579 ec60404_4710_1_3779 Bool.false Bool.true (ec60404_4710_1_7170 j D R z m)

private theorem ec60404_4710_1_7203 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3672) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6269 j D R z m ec60404_4710_1_3672 Bool.false (nat_lit 26214399) (ec60404_4710_1_7186 j D hj R z m)

private theorem ec60404_4710_1_7206 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_2964 ec60404_4710_1_3018) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_2964 ec60404_4710_1_3018 Bool.true Bool.true (ec60404_4710_1_6196 j D R z m ec60404_4710_1_2916 Bool.true (nat_lit 531691198313966349161522824112137830399) (ec60404_4710_1_6190 j D R z m ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_1669 ec60404_4710_1_2163 (ec60404_4710_1_6194 j D R z m ec60404_4710_1_232 ec60404_4710_1_1589 (nat_lit 18446744073709551616) (ec60404_4710_1_6186 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39231885846166754776100481140656256640673403620977088922200)) (ec60404_4710_1_6879 j D R z m))) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_1072 (ec60404_4710_1_4948 z) (ec60404_4710_1_5896 z m) (ec60404_4710_1_6780 j D R z m)) (ec60404_4710_1_5326 j D R z genericMarker))) (ec60404_4710_1_6196 j D R z m ec60404_4710_1_2983 Bool.true (nat_lit 483570327845851669882470399) (ec60404_4710_1_6190 j D R z m (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) ec60404_4710_1_2112 ec60404_4710_1_1818 (ec60404_4710_1_6194 j D R z m (ec60404_4710_1_111 z) ec60404_4710_1_2069 (nat_lit 256) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_987 (ec60404_4710_1_111 z) (ec60404_4710_1_5838 z m) (ec60404_4710_1_6803 j D R z m))) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_437 (ec60404_4710_1_4896 z) (ec60404_4710_1_5311 m) (ec60404_4710_1_6850 j D R z m)) (ec60404_4710_1_5325 j D R z genericMarker)))

private theorem ec60404_4710_1_7209 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3567 ec60404_4710_1_4190) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3567 ec60404_4710_1_4190 Bool.false Bool.false (ec60404_4710_1_7184 j D R z m)

private theorem ec60404_4710_1_7215 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2204 ec60404_4710_1_2885) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6358 j D R z m (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_2204 ec60404_4710_1_2885 (ec60404_4710_1_6376 j D R z m (ec60404_4710_1_4948 z) ec60404_4710_1_2166 (nat_lit 65536) (ec60404_4710_1_6344 j D R z m ec60404_4710_1_1064 (ec60404_4710_1_4948 z) (ec60404_4710_1_6019 j z m) (ec60404_4710_1_6829 j D R z m))) (ec60404_4710_1_6373 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_2132 ec60404_4710_1_1625 (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1005 (ec60404_4710_1_4928 z) (ec60404_4710_1_5987 j z m) (ec60404_4710_1_6846 j D R z m)) (ec60404_4710_1_6984 j D R z m))

private theorem ec60404_4710_1_7216 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2204 ec60404_4710_1_2885) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7215 j D R z m (ec60404_4710_1_5313 j D R z genericMarker)

private theorem ec60404_4710_1_7218 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5347 m) (ec60404_4710_1_5337 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2199 ec60404_4710_1_2677) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6394 j D R z m (ec60404_4710_1_5347 m) (ec60404_4710_1_5337 m) ec60404_4710_1_2199 ec60404_4710_1_2677 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_1185 (ec60404_4710_1_5347 m) (ec60404_4710_1_6075 j D R z m) (ec60404_4710_1_6782 j D R z m)) (ec60404_4710_1_6393 j D R z m (ec60404_4710_1_5232 m) ec60404_4710_1_1086 ec60404_4710_1_1764 ec60404_4710_1_1637 (ec60404_4710_1_6389 j D R z m ec60404_4710_1_483 (ec60404_4710_1_5232 m) (ec60404_4710_1_5741 j z m) (ec60404_4710_1_6914 j D R z m)) (ec60404_4710_1_6403 j D R z m (nat_lit 1) (ec60404_4710_1_6957 j D R z m)))

private theorem ec60404_4710_1_7222 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) ec60404_4710_1_3428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_3698 ec60404_4710_1_3428) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_3698 ec60404_4710_1_3428 Bool.false Bool.false (ec60404_4710_1_7203 j D hj R z m)

private theorem ec60404_4710_1_7224 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2192 ec60404_4710_1_2599) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) ec60404_4710_1_2192 ec60404_4710_1_2599 (ec60404_4710_1_6444 j D R z m (ec60404_4710_1_111 z) ec60404_4710_1_2162 (nat_lit 256) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_588 (ec60404_4710_1_111 z) (ec60404_4710_1_5699 j D R m) (ec60404_4710_1_7019 j D R z m))) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1385 (ec60404_4710_1_4896 z) (ec60404_4710_1_6226 j D R z m) (ec60404_4710_1_6887 j D R z m))

private theorem ec60404_4710_1_7225 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2192 ec60404_4710_1_2599) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7224 j D R z m (ec60404_4710_1_5325 j D R z genericMarker)

private theorem ec60404_4710_1_7230 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ (nat_lit 247588007857076054979965747199)) ec60404_4710_1_3664) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6363 j D R z m ec60404_4710_1_3664 Bool.true (nat_lit 247588007857076054979965747199) (ec60404_4710_1_7216 j D R z genericMarker m)

private theorem ec60404_4710_1_7239 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5416 j m) (ec60404_4710_1_5331 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2223 ec60404_4710_1_2787) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6371 j D R z m (ec60404_4710_1_5416 j m) (ec60404_4710_1_5331 m) ec60404_4710_1_2223 ec60404_4710_1_2787 (ec60404_4710_1_6344 j D R z m ec60404_4710_1_1177 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6054 j D R z m) (ec60404_4710_1_6797 j D R z m)) (ec60404_4710_1_6373 j D R z m (ec60404_4710_1_5232 m) ec60404_4710_1_1063 ec60404_4710_1_1862 ec60404_4710_1_1706 (ec60404_4710_1_6348 j D R z m ec60404_4710_1_624 (ec60404_4710_1_5232 m) (ec60404_4710_1_5786 j z m) (ec60404_4710_1_6911 j D R z m)) (ec60404_4710_1_6378 j D R z m (nat_lit 3) (ec60404_4710_1_6964 j D R z m)))

private theorem ec60404_4710_1_7247 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 38579845218451853537810841599)) ec60404_4710_1_3483) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3483 Bool.true (nat_lit 38579845218451853537810841599) (ec60404_4710_1_7225 j D R z genericMarker m)

private theorem ec60404_4710_1_7258 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2152 ec60404_4710_1_2865) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6358 j D R z m (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) ec60404_4710_1_2152 ec60404_4710_1_2865 (ec60404_4710_1_6388 j D R z m (nat_lit 65536) (ec60404_4710_1_6858 j D R z m)) (ec60404_4710_1_6373 j D R z m (ec60404_4710_1_111 z) ec60404_4710_1_379 ec60404_4710_1_2088 ec60404_4710_1_1625 (ec60404_4710_1_6348 j D R z m ec60404_4710_1_963 (ec60404_4710_1_111 z) (ec60404_4710_1_5968 j z m) (ec60404_4710_1_6859 j D R z m)) (ec60404_4710_1_6984 j D R z m))

private theorem ec60404_4710_1_7259 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2152 ec60404_4710_1_2865) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7258 j D R z m (ec60404_4710_1_4966 z)

private theorem ec60404_4710_1_7260 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2074 ec60404_4710_1_2789) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6394 j D R z m (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_2074 ec60404_4710_1_2789 (ec60404_4710_1_6398 j D R z m (ec60404_4710_1_4948 z) ec60404_4710_1_2021 (nat_lit 65536) (ec60404_4710_1_6383 j D R z m ec60404_4710_1_964 (ec60404_4710_1_4948 z) (ec60404_4710_1_5970 j D R z m) (ec60404_4710_1_6849 j D R z m))) (ec60404_4710_1_6393 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_1956 ec60404_4710_1_1576 (ec60404_4710_1_6878 j D R z m) (ec60404_4710_1_6404 j D R z m (nat_lit 1048576) (ec60404_4710_1_6968 j D R z m)))

private theorem ec60404_4710_1_7261 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2074 ec60404_4710_1_2789) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7260 j D R z m (ec60404_4710_1_5313 j D R z genericMarker)

private theorem ec60404_4710_1_7274 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ (nat_lit 3777893186295716170956799)) ec60404_4710_1_3630) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6363 j D R z m ec60404_4710_1_3630 Bool.true (nat_lit 3777893186295716170956799) (ec60404_4710_1_7259 j D R z m)

private theorem ec60404_4710_1_7275 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.mul (Nat.succ (nat_lit 1127219174)) ec60404_4710_1_3549) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6401 j D R z m ec60404_4710_1_3549 Bool.true (nat_lit 1127219174) (ec60404_4710_1_7261 j D R z genericMarker m)

private theorem ec60404_4710_1_7282 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2284 ec60404_4710_1_2441) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) ec60404_4710_1_2284 ec60404_4710_1_2441 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_885 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5829 j D R z m) (ec60404_4710_1_7004 j D R z m)) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1125 (ec60404_4710_1_5382 m) (ec60404_4710_1_5992 j D R z m) (ec60404_4710_1_6979 j D R z m))

private theorem ec60404_4710_1_7287 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2284 ec60404_4710_1_2441) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7282 j D R z m (ec60404_4710_1_6008 j D R z m genericMarker)

private theorem ec60404_4710_1_7289 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2641 ec60404_4710_1_3469) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7116 j D R z m (ec60404_4710_1_6401 j D R z m ec60404_4710_1_3431 Bool.false (nat_lit 26214399) (ec60404_4710_1_6400 j D R z m (ec60404_4710_1_5411 z m) (ec60404_4710_1_5506 z m) ec60404_4710_1_2388 ec60404_4710_1_2355 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_1447 (ec60404_4710_1_5411 z m) (ec60404_4710_1_6312 j D R z m) (ec60404_4710_1_6384 j D R z m)) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_1372 (ec60404_4710_1_5506 z m) (ec60404_4710_1_6253 j D R z m) (ec60404_4710_1_6677 j D R z m)) (ec60404_4710_1_5410 z m)))

private theorem ec60404_4710_1_7290 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_3675 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3648 ec60404_4710_1_3675) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_3648 ec60404_4710_1_3675 Bool.true Bool.true (ec60404_4710_1_7274 j D R z m)

private theorem ec60404_4710_1_7291 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_3609 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3580 ec60404_4710_1_3609) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_3580 ec60404_4710_1_3609 Bool.true Bool.false (ec60404_4710_1_7275 j D R z genericMarker m)

private theorem ec60404_4710_1_7297 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3139 ec60404_4710_1_3138) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_3139 ec60404_4710_1_3138 Bool.false Bool.false (ec60404_4710_1_6401 j D R z m ec60404_4710_1_3099 Bool.false (nat_lit 26214399) (ec60404_4710_1_6400 j D R z m (ec60404_4710_1_5361 m) (ec60404_4710_1_5395 m) ec60404_4710_1_1877 ec60404_4710_1_2250 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_784 (ec60404_4710_1_5361 m) (ec60404_4710_1_5835 j z m) (ec60404_4710_1_6891 j D R z m)) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_1220 (ec60404_4710_1_5395 m) (ec60404_4710_1_6126 j D R z m) (ec60404_4710_1_6763 j D R z m)) (ec60404_4710_1_5892 m))) (ec60404_4710_1_6401 j D R z m ec60404_4710_1_3089 Bool.false (nat_lit 24) (ec60404_4710_1_6397 j D R z m (ec60404_4710_1_1000 j) (ec60404_4710_1_5237 j D R) ec60404_4710_1_2191 ec60404_4710_1_1917 (ec60404_4710_1_6398 j D R z m (ec60404_4710_1_940 j) ec60404_4710_1_2155 (nat_lit 1048576) (ec60404_4710_1_6383 j D R z m ec60404_4710_1_1151 (ec60404_4710_1_940 j) (ec60404_4710_1_6059 j D R z m) (ec60404_4710_1_6800 j D R z m))) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_838 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5895 j z m) (ec60404_4710_1_6877 j D R z m)) (ec60404_4710_1_5226 j D R)))

private theorem ec60404_4710_1_7298 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 36792607515766004121599)) ec60404_4710_1_3416) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3416 Bool.true (nat_lit 36792607515766004121599) (ec60404_4710_1_7287 j D R z m genericMarker)

private theorem ec60404_4710_1_7312 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2443 ec60404_4710_1_3178) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6364 j D R z m (ec60404_4710_1_5654 j m) (ec60404_4710_1_5686 j m) ec60404_4710_1_2443 ec60404_4710_1_3178 (ec60404_4710_1_6344 j D R z m ec60404_4710_1_1434 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6234 j D R z m) (ec60404_4710_1_6674 j D R z m)) (ec60404_4710_1_6405 j D R z m (ec60404_4710_1_5481 j m) ec60404_4710_1_1709 ec60404_4710_1_2489 (ec60404_4710_1_6955 j D R z m) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1498 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6292 j D R z m) (ec60404_4710_1_6346 j D R z m))) (ec60404_4710_1_7005 j hj m)

private theorem ec60404_4710_1_7313 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3452 ec60404_4710_1_4339) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3452 ec60404_4710_1_4339 Bool.true Bool.false (ec60404_4710_1_7298 j D R z m genericMarker)

private theorem ec60404_4710_1_7314 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2987 ec60404_4710_1_1680) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_2987 ec60404_4710_1_1680 Bool.true Bool.true (ec60404_4710_1_6401 j D R z m ec60404_4710_1_2953 Bool.true (nat_lit 24) (ec60404_4710_1_6394 j D R z m (ec60404_4710_1_5237 j D R) (ec60404_4710_1_4928 z) ec60404_4710_1_1940 ec60404_4710_1_1956 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_838 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5895 j z m) (ec60404_4710_1_6877 j D R z m)) (ec60404_4710_1_6878 j D R z m) (ec60404_4710_1_5322 j D R z genericMarker))) (ec60404_4710_1_6401 j D R z m ec60404_4710_1_1594 Bool.true (nat_lit 1362724365022201115061251292528639) (ec60404_4710_1_6394 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_1544 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6385 j D R z m)) (ec60404_4710_1_6968 j D R z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec60404_4710_1_7322 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ (nat_lit 3276799)) ec60404_4710_1_3853) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6363 j D R z m ec60404_4710_1_3853 Bool.false (nat_lit 3276799) (ec60404_4710_1_7312 j D hj R z m)

private theorem ec60404_4710_1_7327 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_3992 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3553 ec60404_4710_1_3992) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_3553 ec60404_4710_1_3992 Bool.true Bool.true (ec60404_4710_1_7314 j D R z genericMarker m)

private theorem ec60404_4710_1_7330 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_2963 ec60404_4710_1_3540) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_2963 ec60404_4710_1_3540 Bool.false Bool.true (ec60404_4710_1_6269 j D R z m ec60404_4710_1_2923 Bool.false (nat_lit 24) (ec60404_4710_1_6267 j D R z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_1080) (ec60404_4710_1_5237 j D R) ec60404_4710_1_1953 ec60404_4710_1_1938 (ec60404_4710_1_6278 j D R z m ec60404_4710_1_1080 ec60404_4710_1_1875 (nat_lit 1048576) (ec60404_4710_1_6255 j D R z m ec60404_4710_1_908 ec60404_4710_1_1080 (ec60404_4710_1_5946 j z m) (ec60404_4710_1_6804 j D R z m))) (ec60404_4710_1_6263 j D R z m ec60404_4710_1_975 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5972 j z m) (ec60404_4710_1_6789 j D R z m)) (ec60404_4710_1_2951 j D R ec60404_4710_1_1080 (ec60404_4710_1_2933 j D R (ec60404_4710_1_5198 D R) ec60404_4710_1_1155 (ec60404_4710_1_4530 j D R))).1)) (ec60404_4710_1_6269 j D R z m ec60404_4710_1_3498 Bool.true (nat_lit 1127219174) (ec60404_4710_1_6266 j D R z m (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_2065 ec60404_4710_1_2736 (ec60404_4710_1_6278 j D R z m (ec60404_4710_1_4948 z) ec60404_4710_1_2035 (nat_lit 65536) (ec60404_4710_1_6255 j D R z m ec60404_4710_1_1051 (ec60404_4710_1_4948 z) (ec60404_4710_1_6028 j D R z m) (ec60404_4710_1_6759 j D R z m))) (ec60404_4710_1_6280 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_1990 ec60404_4710_1_1468 (ec60404_4710_1_6788 j D R z m) (ec60404_4710_1_6288 j D R z m (nat_lit 1048576) (ec60404_4710_1_6902 j D R z m))) (ec60404_4710_1_5313 j D R z genericMarker)))

private theorem ec60404_4710_1_7334 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2827 ec60404_4710_1_3741) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6437 j D R z m (ec60404_4710_1_5654 j m) (ec60404_4710_1_5686 j m) ec60404_4710_1_2827 ec60404_4710_1_3741 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1773 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6410 j D R z m) (ec60404_4710_1_6696 j D R z m)) (ec60404_4710_1_6471 j D R z m (ec60404_4710_1_5481 j m) ec60404_4710_1_2566 ec60404_4710_1_2849 (ec60404_4710_1_6941 j D R z m) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1793 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6421 j D R z m) (ec60404_4710_1_6431 j D R z m))) (ec60404_4710_1_7005 j hj m)

private theorem ec60404_4710_1_7339 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_2533 ec60404_4710_1_2853) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_2533 ec60404_4710_1_2853 Bool.true Bool.false (ec60404_4710_1_6269 j D R z m ec60404_4710_1_2474 Bool.true (nat_lit 1572863) (ec60404_4710_1_6266 j D R z m ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_1526 ec60404_4710_1_1490 (ec60404_4710_1_6278 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1476 (nat_lit 100) (ec60404_4710_1_6255 j D R z m ec60404_4710_1_46 ec60404_4710_1_1001 ec60404_4710_1_597 (ec60404_4710_1_6882 j D R z m))) (ec60404_4710_1_6288 j D R z m (nat_lit 70) (ec60404_4710_1_6902 j D R z m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec60404_4710_1_6269 j D R z m ec60404_4710_1_2822 Bool.false (nat_lit 26214399) (ec60404_4710_1_6275 j D R z m (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_1525 ec60404_4710_1_2094 (ec60404_4710_1_6255 j D R z m ec60404_4710_1_204 (ec60404_4710_1_5426 j m) ec60404_4710_1_1435 (ec60404_4710_1_6874 j D R z m)) (ec60404_4710_1_6263 j D R z m ec60404_4710_1_1109 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6041 j D R z m) (ec60404_4710_1_6742 j D R z m)) (ec60404_4710_1_5696 j m)))

private theorem ec60404_4710_1_7340 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_3777 ec60404_4710_1_3811) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_3777 ec60404_4710_1_3811 Bool.true Bool.true (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3752 Bool.true (nat_lit 107374182399) (ec60404_4710_1_6190 j D R z m (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_2371 ec60404_4710_1_3003 (ec60404_4710_1_6194 j D R z m (ec60404_4710_1_5321 m) ec60404_4710_1_2335 (nat_lit 65536) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1275 (ec60404_4710_1_5321 m) (ec60404_4710_1_6036 j D R z m) (ec60404_4710_1_6725 j D R z m))) (ec60404_4710_1_6197 j D R z m (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_2300 ec60404_4710_1_1650 (ec60404_4710_1_6185 j D R z m ec60404_4710_1_1226 (ec60404_4710_1_5231 m) (ec60404_4710_1_6016 j D R z m) (ec60404_4710_1_6741 j D R z m)) (ec60404_4710_1_6896 j D R z m)) (ec60404_4710_1_6020 j D R z m genericMarker))) (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3788 Bool.true (nat_lit 7036874417766399) (ec60404_4710_1_6190 j D R z m (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_2397 ec60404_4710_1_3032 (ec60404_4710_1_6194 j D R z m (ec60404_4710_1_5382 m) ec60404_4710_1_2361 (nat_lit 65536) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1342 (ec60404_4710_1_5382 m) (ec60404_4710_1_6061 j D R z m) (ec60404_4710_1_6712 j D R z m))) (ec60404_4710_1_6197 j D R z m (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_2318 ec60404_4710_1_1650 (ec60404_4710_1_6185 j D R z m ec60404_4710_1_1275 (ec60404_4710_1_5321 m) (ec60404_4710_1_6036 j D R z m) (ec60404_4710_1_6725 j D R z m)) (ec60404_4710_1_6896 j D R z m)) (ec60404_4710_1_6073 j D R z m genericMarker)))

private theorem ec60404_4710_1_7351 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2509 ec60404_4710_1_2650) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7159 j D R z m (ec60404_4710_1_6817 j hj m)

private theorem ec60404_4710_1_7353 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2961 ec60404_4710_1_3307) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_2961 ec60404_4710_1_3307 Bool.false Bool.false (ec60404_4710_1_6363 j D R z m ec60404_4710_1_2909 Bool.false (nat_lit 99) (ec60404_4710_1_6364 j D R z m (ec60404_4710_1_5232 m) (ec60404_4710_1_5224 m) ec60404_4710_1_1884 ec60404_4710_1_1979 (ec60404_4710_1_6919 j D R z m) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_816 (ec60404_4710_1_5224 m) (ec60404_4710_1_5876 j z m) (ec60404_4710_1_6888 j D R z m)) (ec60404_4710_1_5217 m))) (ec60404_4710_1_6363 j D R z m ec60404_4710_1_3283 Bool.false (nat_lit 3276799) (ec60404_4710_1_6374 j D R z m (ec60404_4710_1_5361 m) (ec60404_4710_1_5395 m) ec60404_4710_1_2041 ec60404_4710_1_2407 (ec60404_4710_1_6344 j D R z m ec60404_4710_1_900 (ec60404_4710_1_5361 m) (ec60404_4710_1_5918 j z m) (ec60404_4710_1_6873 j D R z m)) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1393 (ec60404_4710_1_5395 m) (ec60404_4710_1_6219 j D R z m) (ec60404_4710_1_6716 j D R z m)) (ec60404_4710_1_5892 m)))

private theorem ec60404_4710_1_7354 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 8566446489599)) ec60404_4710_1_4173) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_4173 Bool.false (nat_lit 8566446489599) (ec60404_4710_1_7334 j D hj R z m)

private theorem ec60404_4710_1_7370 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2566 ec60404_4710_1_1965) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6471 j D R z m ec60404_4710_1_379 ec60404_4710_1_2566 ec60404_4710_1_1965 (ec60404_4710_1_6941 j D R z m) (ec60404_4710_1_7049 j D R z m)

private theorem ec60404_4710_1_7371 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ (nat_lit 49)) ec60404_4710_1_3661) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6363 j D R z m ec60404_4710_1_3661 Bool.true (nat_lit 49) (ec60404_4710_1_7351 j D hj R z m)

private theorem ec60404_4710_1_7373 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_4501 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_4017 ec60404_4710_1_4501) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_4017 ec60404_4710_1_4501 Bool.false Bool.true (ec60404_4710_1_7353 j D R z m)

private theorem ec60404_4710_1_7379 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_3114 ec60404_4710_1_3651) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_3114 ec60404_4710_1_3651 Bool.false Bool.true (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3073 Bool.false (nat_lit 461168601842738790399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6184 j D R z m) (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) ec60404_4710_1_1867 ec60404_4710_1_2186 (ec60404_4710_1_6194 j D R z m (ec60404_4710_1_4896 z) ec60404_4710_1_1838 (nat_lit 1048576) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_437 (ec60404_4710_1_4896 z) (ec60404_4710_1_5311 m) (ec60404_4710_1_6850 j D R z m))) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_1156 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5937 z m) (ec60404_4710_1_6770 j D R z m)) (ec60404_4710_1_5268 j D R z))) (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3631 Bool.true (nat_lit 123794003928538027489912422399) (ec60404_4710_1_6190 j D R z m (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) ec60404_4710_1_2153 ec60404_4710_1_2874 (ec60404_4710_1_6194 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_2130 (nat_lit 65536) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1002 (ec60404_4710_1_4928 z) (ec60404_4710_1_5875 z m) (ec60404_4710_1_6792 j D R z m))) (ec60404_4710_1_6197 j D R z m (ec60404_4710_1_111 z) ec60404_4710_1_379 ec60404_4710_1_2081 ec60404_4710_1_1650 (ec60404_4710_1_6185 j D R z m ec60404_4710_1_987 (ec60404_4710_1_111 z) (ec60404_4710_1_5838 z m) (ec60404_4710_1_6803 j D R z m)) (ec60404_4710_1_6896 j D R z m)) (ec60404_4710_1_4966 z)))

private theorem ec60404_4710_1_7383 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_3510 ec60404_4710_1_2809) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_3510 ec60404_4710_1_2809 Bool.false Bool.true (ec60404_4710_1_6269 j D R z m ec60404_4710_1_3478 Bool.false (nat_lit 26214399) (ec60404_4710_1_6277 j D R z m (ec60404_4710_1_5454 z m) (ec60404_4710_1_5463 z m) ec60404_4710_1_2957 ec60404_4710_1_1578 (ec60404_4710_1_6279 j D R z m (ec60404_4710_1_4958 z) (ec60404_4710_1_5395 m) ec60404_4710_1_1714 ec60404_4710_1_2145 (ec60404_4710_1_6255 j D R z m ec60404_4710_1_580 (ec60404_4710_1_4958 z) (ec60404_4710_1_5803 j z m) (ec60404_4710_1_6844 j D R z m)) (ec60404_4710_1_6255 j D R z m ec60404_4710_1_1210 (ec60404_4710_1_5395 m) (ec60404_4710_1_6119 j D R z m) (ec60404_4710_1_6703 j D R z m))) (ec60404_4710_1_6263 j D R z m ec60404_4710_1_270 (ec60404_4710_1_5463 z m) (ec60404_4710_1_5536 j m) (ec60404_4710_1_6864 j D R z m)) (ec60404_4710_1_6129 j D R z genericMarker m genericMarker_1))) (ec60404_4710_1_6269 j D R z m ec60404_4710_1_2775 Bool.true (nat_lit 73873435852799) (ec60404_4710_1_6266 j D R z m ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_1502 ec60404_4710_1_2028 (ec60404_4710_1_6278 j D R z m ec60404_4710_1_232 ec60404_4710_1_1460 (nat_lit 18446744073709551616) (ec60404_4710_1_6255 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5450897460088804465268406452224100)) (ec60404_4710_1_6894 j D R z m))) (ec60404_4710_1_6263 j D R z m ec60404_4710_1_1051 (ec60404_4710_1_4948 z) (ec60404_4710_1_6028 j D R z m) (ec60404_4710_1_6759 j D R z m)) (ec60404_4710_1_5326 j D R z genericMarker)))

private theorem ec60404_4710_1_7384 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_3273 ec60404_4710_1_3967) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_3273 ec60404_4710_1_3967 Bool.false Bool.false (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3232 Bool.false (nat_lit 1638399) (ec60404_4710_1_6193 j D R z m (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m) ec60404_4710_1_1872 ec60404_4710_1_2429 (ec60404_4710_1_6186 j D R z m ec60404_4710_1_674 (ec60404_4710_1_5232 m) (ec60404_4710_1_5477 z m) (ec60404_4710_1_6840 j D R z m)) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_1422 (ec60404_4710_1_5257 m) (ec60404_4710_1_6138 j D R z m) (ec60404_4710_1_6528 j D R z m)) (ec60404_4710_1_5409 m))) (ec60404_4710_1_6191 j D R z m ec60404_4710_1_3164 ec60404_4710_1_2932 Bool.false Bool.false (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3130 Bool.false (nat_lit 24) (ec60404_4710_1_6195 j D R z m ec60404_4710_1_382 ec60404_4710_1_232 ec60404_4710_1_2502 ec60404_4710_1_1585 (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1483 ec60404_4710_1_382 (ec60404_4710_1_6166 j D R z m) (ec60404_4710_1_6188 j D R z m)) (ec60404_4710_1_6886 j D R z m) ec60404_4710_1_1105)) (ec60404_4710_1_6196 j D R z m ec60404_4710_1_2903 Bool.false (nat_lit 1638399) (ec60404_4710_1_6193 j D R z m (ec60404_4710_1_5224 m) (ec60404_4710_1_5232 m) ec60404_4710_1_1933 ec60404_4710_1_1870 (ec60404_4710_1_6186 j D R z m ec60404_4710_1_792 (ec60404_4710_1_5224 m) (ec60404_4710_1_5641 z m) (ec60404_4710_1_6831 j D R z m)) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_674 (ec60404_4710_1_5232 m) (ec60404_4710_1_5477 z m) (ec60404_4710_1_6840 j D R z m)) (ec60404_4710_1_5217 m))))

private theorem ec60404_4710_1_7389 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) ec60404_4710_1_4558 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4196 ec60404_4710_1_4558) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_4196 ec60404_4710_1_4558 Bool.true Bool.true (ec60404_4710_1_7379 j D R z m)

private theorem ec60404_4710_1_7409 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2303 ec60404_4710_1_3030) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6396 j D R z m (ec60404_4710_1_5654 j m) (ec60404_4710_1_5686 j m) ec60404_4710_1_2303 ec60404_4710_1_3030 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_1278 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6171 j D R z m) (ec60404_4710_1_6737 j D R z m)) (ec60404_4710_1_6393 j D R z m (ec60404_4710_1_5426 j m) (ec60404_4710_1_5481 j m) ec60404_4710_1_1653 ec60404_4710_1_2317 (ec60404_4710_1_6389 j D R z m ec60404_4710_1_187 (ec60404_4710_1_5426 j m) ec60404_4710_1_1453 (ec60404_4710_1_6935 j D R z m)) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_1312 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6232 j D R z m) (ec60404_4710_1_6718 j D R z m))) (ec60404_4710_1_7005 j hj m)

private theorem ec60404_4710_1_7423 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_1789 ec60404_4710_1_3976) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_1789 ec60404_4710_1_3976 Bool.false Bool.true (ec60404_4710_1_6196 j D R z m ec60404_4710_1_1720 Bool.false (nat_lit 107374182399) (ec60404_4710_1_6193 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 (nat_lit 0) ec60404_4710_1_1640 (ec60404_4710_1_6192 j D R z m) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_44 ec60404_4710_1_364 ec60404_4710_1_545 (ec60404_4710_1_6871 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec60404_4710_1_7086 j D R z m genericMarker)

private theorem ec60404_4710_1_7424 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3737) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6401 j D R z m ec60404_4710_1_3737 Bool.false (nat_lit 26214399) (ec60404_4710_1_7409 j D hj R z m)

private theorem ec60404_4710_1_7435 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_3625 ec60404_4710_1_3535) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_3625 ec60404_4710_1_3535 Bool.false Bool.false (ec60404_4710_1_6269 j D R z m ec60404_4710_1_3605 Bool.false (nat_lit 26214399) (ec60404_4710_1_6275 j D R z m (ec60404_4710_1_5332 m) (ec60404_4710_1_5299 m) ec60404_4710_1_1825 ec60404_4710_1_2997 (ec60404_4710_1_6255 j D R z m ec60404_4710_1_827 (ec60404_4710_1_5332 m) (ec60404_4710_1_5897 j z m) (ec60404_4710_1_6813 j D R z m)) (ec60404_4710_1_6280 j D R z m (ec60404_4710_1_5231 m) ec60404_4710_1_1080 ec60404_4710_1_2127 ec60404_4710_1_1894 (ec60404_4710_1_6263 j D R z m ec60404_4710_1_1168 (ec60404_4710_1_5231 m) (ec60404_4710_1_6077 j D R z m) (ec60404_4710_1_6722 j D R z m)) (ec60404_4710_1_6263 j D R z m ec60404_4710_1_908 ec60404_4710_1_1080 (ec60404_4710_1_5946 j z m) (ec60404_4710_1_6804 j D R z m))) (ec60404_4710_1_5974 j D R z m genericMarker))) (ec60404_4710_1_6269 j D R z m ec60404_4710_1_3495 Bool.false (nat_lit 26214399) (ec60404_4710_1_6277 j D R z m (ec60404_4710_1_5413 m) (ec60404_4710_1_5361 m) ec60404_4710_1_2890 ec60404_4710_1_1783 (ec60404_4710_1_6279 j D R z m (ec60404_4710_1_5231 m) (ec60404_4710_1_5232 m) ec60404_4710_1_2106 ec60404_4710_1_1667 (ec60404_4710_1_6255 j D R z m ec60404_4710_1_1168 (ec60404_4710_1_5231 m) (ec60404_4710_1_6077 j D R z m) (ec60404_4710_1_6722 j D R z m)) (ec60404_4710_1_6255 j D R z m ec60404_4710_1_516 (ec60404_4710_1_5232 m) (ec60404_4710_1_5739 j z m) (ec60404_4710_1_6852 j D R z m))) (ec60404_4710_1_6263 j D R z m ec60404_4710_1_758 (ec60404_4710_1_5361 m) (ec60404_4710_1_5834 j z m) (ec60404_4710_1_6830 j D R z m)) (ec60404_4710_1_6000 j D R z m genericMarker)))

private theorem ec60404_4710_1_7436 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (ec60404_4710_1_5232 m))) (Nat.add ec60404_4710_1_2380 ec60404_4710_1_2055) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6436 j D R z m (ec60404_4710_1_5231 m) (ec60404_4710_1_5232 m) ec60404_4710_1_2380 ec60404_4710_1_2055 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1003 (ec60404_4710_1_5231 m) (ec60404_4710_1_5922 j D R z m) (ec60404_4710_1_6993 j D R z m)) (ec60404_4710_1_7036 j D R z m)

private theorem ec60404_4710_1_7438 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) ec60404_4710_1_4042 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_4304 ec60404_4710_1_4042) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_4304 ec60404_4710_1_4042 Bool.false Bool.true (ec60404_4710_1_7435 j D R z m genericMarker)

private theorem ec60404_4710_1_7444 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (ec60404_4710_1_5361 m) ec60404_4710_1_2653 → @Eq Real (ec60404_4710_1_5361 m) (ec60404_4710_1_5413 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3261 ec60404_4710_1_2653) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6442 j D R z m (ec60404_4710_1_5413 m) (ec60404_4710_1_5361 m) ec60404_4710_1_3261 ec60404_4710_1_2653 (ec60404_4710_1_7436 j D R z m)

private theorem ec60404_4710_1_7455 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5532 j m) (ec60404_4710_1_5471 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2857 ec60404_4710_1_3340) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_5532 j m) (ec60404_4710_1_5471 j m) ec60404_4710_1_2857 ec60404_4710_1_3340 (ec60404_4710_1_6444 j D R z m (ec60404_4710_1_5481 j m) ec60404_4710_1_2847 (nat_lit 65536) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1793 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6421 j D R z m) (ec60404_4710_1_6431 j D R z m))) (ec60404_4710_1_7370 j D R z m)

private theorem ec60404_4710_1_7457 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2402 ec60404_4710_1_1965) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6438 j D R z m (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_2402 ec60404_4710_1_1965 (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1085 (ec60404_4710_1_5321 m) (ec60404_4710_1_5947 j D R z m) (ec60404_4710_1_6987 j D R z m)) (ec60404_4710_1_7049 j D R z m)

private theorem ec60404_4710_1_7467 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5320 m) (ec60404_4710_1_5228 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2137 ec60404_4710_1_2375) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_5320 m) (ec60404_4710_1_5228 m) ec60404_4710_1_2137 ec60404_4710_1_2375 (ec60404_4710_1_6444 j D R z m (ec60404_4710_1_5224 m) ec60404_4710_1_2084 (nat_lit 10) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_316 (ec60404_4710_1_5224 m) (ec60404_4710_1_5397 m) (ec60404_4710_1_7025 j D R z m))) (ec60404_4710_1_6445 j D R z m (ec60404_4710_1_111 m) ec60404_4710_1_2327 (nat_lit 7) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_976 (ec60404_4710_1_111 m) (ec60404_4710_1_5885 j D R z m) (ec60404_4710_1_7000 j D R z m)))

private theorem ec60404_4710_1_7473 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3052 ec60404_4710_1_3118) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_3052 ec60404_4710_1_3118 Bool.false Bool.false (ec60404_4710_1_6363 j D R z m ec60404_4710_1_2996 Bool.false (nat_lit 3276899) (ec60404_4710_1_6364 j D R z m (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_1687 ec60404_4710_1_2236 (ec60404_4710_1_6344 j D R z m ec60404_4710_1_147 (ec60404_4710_1_5426 j m) ec60404_4710_1_1419 (ec60404_4710_1_6942 j D R z m)) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1177 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6054 j D R z m) (ec60404_4710_1_6797 j D R z m)) (ec60404_4710_1_5696 j m))) (ec60404_4710_1_6363 j D R z m ec60404_4710_1_3072 Bool.false (nat_lit 3276799) (ec60404_4710_1_6374 j D R z m (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_2149 ec60404_4710_1_1930 (ec60404_4710_1_6388 j D R z m (nat_lit 43) (ec60404_4710_1_6858 j D R z m)) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_717 (ec60404_4710_1_4958 z) (ec60404_4710_1_5836 j z m) (ec60404_4710_1_6899 j D R z m)) (ec60404_4710_1_4988 z)))

private theorem ec60404_4710_1_7476 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2356 ec60404_4710_1_1965) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6438 j D R z m (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_2356 ec60404_4710_1_1965 (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1003 (ec60404_4710_1_5231 m) (ec60404_4710_1_5922 j D R z m) (ec60404_4710_1_6993 j D R z m)) (ec60404_4710_1_7049 j D R z m)

private theorem ec60404_4710_1_7478 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2137 ec60404_4710_1_2375) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7467 j D R z m (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec60404_4710_1_111 m) ec60404_4710_1_1091 ec60404_4710_1_357 (ec60404_4710_1_5320 m) (ec60404_4710_1_5228 m) (ec60404_4710_1_5171 m (nat_lit 10) ec60404_4710_1_1001 (ec60404_4710_1_5224 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_5193 m ec60404_4710_1_1001) (ec60404_4710_1_5224 m) (ec60404_4710_1_5277 m) (ec60404_4710_1_5823 m) (ec60404_4710_1_5823 m))) (ec60404_4710_1_5171 m (nat_lit 7) ec60404_4710_1_232 (ec60404_4710_1_111 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_5249 m) (ec60404_4710_1_111 m) (ec60404_4710_1_5249 m) (ec60404_4710_1_5209 m ec60404_4710_1_232 (ec60404_4710_1_5249 m) ec60404_4710_1_232 (ec60404_4710_1_5249 m) (ec60404_4710_1_5216 m) ec60404_4710_1_332 (ec60404_4710_1_5262 m)) (ec60404_4710_1_5216 m))) (ec60404_4710_1_5884 j D R z m genericMarker) ec60404_4710_1_4703)

private theorem ec60404_4710_1_7483 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5237 j D R) (ec60404_4710_1_111 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2107 ec60404_4710_1_2159) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_5237 j D R) (ec60404_4710_1_111 z) ec60404_4710_1_2107 ec60404_4710_1_2159 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_458 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5589 m) (ec60404_4710_1_7022 j D R z m)) (ec60404_4710_1_7023 j D R z m)

private theorem ec60404_4710_1_7484 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2107 ec60404_4710_1_2159) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7483 j D R z m (ec60404_4710_1_5298 j D R z genericMarker)

private theorem ec60404_4710_1_7496 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 13107199)) ec60404_4710_1_3305) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3305 Bool.true (nat_lit 13107199) (ec60404_4710_1_7478 j D R z m genericMarker)

private theorem ec60404_4710_1_7497 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5506 z m) (ec60404_4710_1_5694 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2483 ec60404_4710_1_3560) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6441 j D R z m (ec60404_4710_1_5506 z m) (ec60404_4710_1_5694 j m) ec60404_4710_1_2483 ec60404_4710_1_3560 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1180 (ec60404_4710_1_5506 z m) (ec60404_4710_1_6039 j D R z m) (ec60404_4710_1_6963 j D R z m)) (ec60404_4710_1_6438 j D R z m (ec60404_4710_1_5654 j m) ec60404_4710_1_1079 ec60404_4710_1_2813 ec60404_4710_1_2045 (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1773 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6410 j D R z m) (ec60404_4710_1_6696 j D R z m)) (ec60404_4710_1_6448 j D R z m (nat_lit 8) (ec60404_4710_1_7039 j D R z m)))

private theorem ec60404_4710_1_7502 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 8169724)) ec60404_4710_1_3180) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3180 Bool.true (nat_lit 8169724) (ec60404_4710_1_7484 j D R z genericMarker m)

private theorem ec60404_4710_1_7510 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_3515 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3328 ec60404_4710_1_3515) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3328 ec60404_4710_1_3515 Bool.true Bool.true (ec60404_4710_1_7496 j D R z m genericMarker)

private theorem ec60404_4710_1_7518 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_3683 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3213 ec60404_4710_1_3683) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3213 ec60404_4710_1_3683 Bool.true Bool.true (ec60404_4710_1_7502 j D R z genericMarker m)

private theorem ec60404_4710_1_7540 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2908 ec60404_4710_1_2959) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_2908 ec60404_4710_1_2959 Bool.false Bool.false (ec60404_4710_1_6401 j D R z m ec60404_4710_1_2855 Bool.false (nat_lit 26214399) (ec60404_4710_1_6396 j D R z m (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_1662 ec60404_4710_1_2067 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_187 (ec60404_4710_1_5426 j m) ec60404_4710_1_1453 (ec60404_4710_1_6935 j D R z m)) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_1034 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5985 j D R z m) (ec60404_4710_1_6833 j D R z m)) (ec60404_4710_1_5696 j m))) (ec60404_4710_1_6401 j D R z m ec60404_4710_1_2924 Bool.false (nat_lit 26214399) (ec60404_4710_1_6400 j D R z m (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_2033 ec60404_4710_1_1821 (ec60404_4710_1_6398 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_1960 (nat_lit 43) (ec60404_4710_1_6383 j D R z m ec60404_4710_1_926 (ec60404_4710_1_4928 z) (ec60404_4710_1_5942 j D R z m) (ec60404_4710_1_6863 j D R z m))) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_669 (ec60404_4710_1_4958 z) (ec60404_4710_1_5802 j z m) (ec60404_4710_1_6904 j D R z m)) (ec60404_4710_1_4988 z)))

private theorem ec60404_4710_1_7542 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_1992 ec60404_4710_1_2235) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_1992 ec60404_4710_1_2235 (ec60404_4710_1_6444 j D R z m ec60404_4710_1_232 ec60404_4710_1_1943 (nat_lit 18446744073709551616) (ec60404_4710_1_6432 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3129968892664491404482545188028885409102936025574677308941300)) (ec60404_4710_1_7040 j D R z m))) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_871 (ec60404_4710_1_4948 z) (ec60404_4710_1_5791 j D R z m) (ec60404_4710_1_7008 j D R z m))

private theorem ec60404_4710_1_7543 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_1992 ec60404_4710_1_2235) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7542 j D R z m (ec60404_4710_1_5326 j D R z genericMarker)

private theorem ec60404_4710_1_7546 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3794 ec60404_4710_1_3584) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3794 ec60404_4710_1_3584 Bool.false Bool.false (ec60404_4710_1_6443 j D R z m ec60404_4710_1_3768 Bool.false (nat_lit 8566446489599) (ec60404_4710_1_6442 j D R z m (ec60404_4710_1_5361 m) (ec60404_4710_1_5395 m) ec60404_4710_1_2665 ec60404_4710_1_2782 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1469 (ec60404_4710_1_5361 m) (ec60404_4710_1_6240 j D R z m) (ec60404_4710_1_6842 j D R z m)) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1693 (ec60404_4710_1_5395 m) (ec60404_4710_1_6386 j D R z m) (ec60404_4710_1_6731 j D R z m)) (ec60404_4710_1_5892 m))) (ec60404_4710_1_7120 j D R z m)

private theorem ec60404_4710_1_7548 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_4377 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3917 ec60404_4710_1_4377) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_3917 ec60404_4710_1_4377 Bool.false Bool.false (ec60404_4710_1_7540 j D R z m)

private theorem ec60404_4710_1_7554 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 42418988415486127794066848379891928268799)) ec60404_4710_1_3151) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3151 Bool.true (nat_lit 42418988415486127794066848379891928268799) (ec60404_4710_1_7543 j D R z genericMarker m)

private theorem ec60404_4710_1_7555 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2195 ec60404_4710_1_1965) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6438 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_2195 ec60404_4710_1_1965 (ec60404_4710_1_6434 j D R z m ec60404_4710_1_791 (ec60404_4710_1_4928 z) (ec60404_4710_1_5747 j D R z m) (ec60404_4710_1_7013 j D R z m)) (ec60404_4710_1_7049 j D R z m)

private theorem ec60404_4710_1_7558 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Real (ec60404_4710_1_5232 m) (ec60404_4710_1_5224 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2055 ec60404_4710_1_2072) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6437 j D R z m (ec60404_4710_1_5232 m) (ec60404_4710_1_5224 m) ec60404_4710_1_2055 ec60404_4710_1_2072 (ec60404_4710_1_7036 j D R z m) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_316 (ec60404_4710_1_5224 m) (ec60404_4710_1_5397 m) (ec60404_4710_1_7025 j D R z m))

private theorem ec60404_4710_1_7559 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2055 ec60404_4710_1_2072) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7558 j D R z m (ec60404_4710_1_5217 m)

private theorem ec60404_4710_1_7568 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4360 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4361 ec60404_4710_1_4360) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4361 ec60404_4710_1_4360 Bool.false Bool.true (ec60404_4710_1_7546 j D R z m)

private theorem ec60404_4710_1_7570 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_3746 ec60404_4710_1_3569) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_3746 ec60404_4710_1_3569 Bool.false Bool.true (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3731 Bool.false (nat_lit 107374182399) (ec60404_4710_1_6193 j D R z m (ec60404_4710_1_5299 m) (ec60404_4710_1_5332 m) ec60404_4710_1_3200 ec60404_4710_1_1995 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6184 j D R z m) (ec60404_4710_1_5231 m) ec60404_4710_1_1080 ec60404_4710_1_2290 ec60404_4710_1_2053 (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1226 (ec60404_4710_1_5231 m) (ec60404_4710_1_6016 j D R z m) (ec60404_4710_1_6741 j D R z m)) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_905 ec60404_4710_1_1080 (ec60404_4710_1_5810 z m) (ec60404_4710_1_6811 j D R z m))) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_864 (ec60404_4710_1_5332 m) (ec60404_4710_1_5732 z m) (ec60404_4710_1_6824 j D R z m)) (ec60404_4710_1_5974 j D R z m genericMarker))) (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3524 Bool.true (nat_lit 1638399) (ec60404_4710_1_6190 j D R z m (ec60404_4710_1_5386 m) (ec60404_4710_1_5314 m) ec60404_4710_1_2040 ec60404_4710_1_2799 (ec60404_4710_1_6194 j D R z m (ec60404_4710_1_5332 m) ec60404_4710_1_1993 (nat_lit 65536) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_864 (ec60404_4710_1_5332 m) (ec60404_4710_1_5732 z m) (ec60404_4710_1_6824 j D R z m))) (ec60404_4710_1_6197 j D R z m (ec60404_4710_1_5224 m) ec60404_4710_1_379 ec60404_4710_1_1922 ec60404_4710_1_1650 (ec60404_4710_1_6185 j D R z m ec60404_4710_1_792 (ec60404_4710_1_5224 m) (ec60404_4710_1_5641 z m) (ec60404_4710_1_6831 j D R z m)) (ec60404_4710_1_6896 j D R z m)) (ec60404_4710_1_5639 m)))

private theorem ec60404_4710_1_7581 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4185 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3185 ec60404_4710_1_4185) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3185 ec60404_4710_1_4185 Bool.true Bool.false (ec60404_4710_1_7554 j D R z genericMarker m)

private theorem ec60404_4710_1_7583 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2159 ec60404_4710_1_1965) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6438 j D R z m (ec60404_4710_1_111 z) ec60404_4710_1_379 ec60404_4710_1_2159 ec60404_4710_1_1965 (ec60404_4710_1_7023 j D R z m) (ec60404_4710_1_7049 j D R z m)

private theorem ec60404_4710_1_7584 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 131071999)) ec60404_4710_1_3065) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3065 Bool.false (nat_lit 131071999) (ec60404_4710_1_7559 j D R z m)

private theorem ec60404_4710_1_7585 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) ec60404_4710_1_4390 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4354 ec60404_4710_1_4390) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_4354 ec60404_4710_1_4390 Bool.true Bool.true (ec60404_4710_1_7570 j D R z m genericMarker)

private theorem ec60404_4710_1_7589 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_1736 ec60404_4710_1_2713) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_1736 ec60404_4710_1_2713 Bool.true Bool.true (ec60404_4710_1_6363 j D R z m ec60404_4710_1_1676 Bool.true (nat_lit 299315535325368917388666189954833335882625446354943789) (ec60404_4710_1_6358 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6352 j D R z m)) (ec60404_4710_1_6975 j D R z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec60404_4710_1_7123 j D R z m)

private theorem ec60404_4710_1_7594 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_4389 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3356 ec60404_4710_1_4389) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_3356 ec60404_4710_1_4389 Bool.true Bool.true (ec60404_4710_1_7589 j D R z m)

private theorem ec60404_4710_1_7597 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_3638 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3111 ec60404_4710_1_3638) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3111 ec60404_4710_1_3638 Bool.false Bool.false (ec60404_4710_1_7584 j D R z m)

private theorem ec60404_4710_1_7613 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6435 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5232 m) ec60404_4710_1_1086) (Nat.add ec60404_4710_1_2031 ec60404_4710_1_2036) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6438 j D R z m (ec60404_4710_1_5232 m) ec60404_4710_1_1086 ec60404_4710_1_2031 ec60404_4710_1_2036 (ec60404_4710_1_6434 j D R z m ec60404_4710_1_184 (ec60404_4710_1_5232 m) ec60404_4710_1_1454 (ec60404_4710_1_7031 j D R z m)) (ec60404_4710_1_6448 j D R z m (nat_lit 1) (ec60404_4710_1_7039 j D R z m))

private theorem ec60404_4710_1_7626 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2857 ec60404_4710_1_3340) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7455 j D R z m (ec60404_4710_1_6817 j hj m)

private theorem ec60404_4710_1_7641 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 130713599)) ec60404_4710_1_3997) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3997 Bool.true (nat_lit 130713599) (ec60404_4710_1_7626 j D hj R z m)

private theorem ec60404_4710_1_7657 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4442 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4016 ec60404_4710_1_4442) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4016 ec60404_4710_1_4442 Bool.true Bool.true (ec60404_4710_1_7641 j D hj R z m)

private theorem ec60404_4710_1_7660 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2037 ec60404_4710_1_1961) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_2037 ec60404_4710_1_1961 (ec60404_4710_1_6444 j D R z m ec60404_4710_1_1001 ec60404_4710_1_2008 (nat_lit 100) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_20 ec60404_4710_1_1001 ec60404_4710_1_635 (ec60404_4710_1_7035 j D R z m))) (ec60404_4710_1_6453 j D R z m (nat_lit 70) (ec60404_4710_1_7045 j D R z m))

private theorem ec60404_4710_1_7661 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2037 ec60404_4710_1_1961) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7660 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_4710_1_7666 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Real (ec60404_4710_1_5361 m) (ec60404_4710_1_5413 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3261 ec60404_4710_1_2653) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7444 j D R z m (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1469 (ec60404_4710_1_5361 m) (ec60404_4710_1_6240 j D R z m) (ec60404_4710_1_6842 j D R z m))

private theorem ec60404_4710_1_7670 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3261 ec60404_4710_1_2653) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7666 j D R z m (ec60404_4710_1_6000 j D R z m genericMarker)

private theorem ec60404_4710_1_7672 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 770981494783)) ec60404_4710_1_3004) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3004 Bool.true (nat_lit 770981494783) (ec60404_4710_1_7661 j D R z m)

private theorem ec60404_4710_1_7687 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 8566446489599)) ec60404_4710_1_3933) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3933 Bool.false (nat_lit 8566446489599) (ec60404_4710_1_7670 j D R z m genericMarker)

private theorem ec60404_4710_1_7689 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3161 ec60404_4710_1_4009) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_3161 ec60404_4710_1_4009 Bool.false Bool.false (ec60404_4710_1_6401 j D R z m ec60404_4710_1_3131 Bool.false (nat_lit 26214399) (ec60404_4710_1_6400 j D R z m (ec60404_4710_1_5463 z m) (ec60404_4710_1_5411 z m) ec60404_4710_1_1690 ec60404_4710_1_2386 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_275 (ec60404_4710_1_5463 z m) (ec60404_4710_1_5522 j m) (ec60404_4710_1_6925 j D R z m)) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_1447 (ec60404_4710_1_5411 z m) (ec60404_4710_1_6312 j D R z m) (ec60404_4710_1_6384 j D R z m)) (ec60404_4710_1_5997 z m))) (ec60404_4710_1_7297 j D R z m)

private theorem ec60404_4710_1_7692 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4559 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3945 ec60404_4710_1_4559) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3945 ec60404_4710_1_4559 Bool.false Bool.false (ec60404_4710_1_7687 j D R z m genericMarker)

private theorem ec60404_4710_1_7711 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3596 ec60404_4710_1_3707) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7130 j D R z m (ec60404_4710_1_6443 j D R z m ec60404_4710_1_3684 Bool.false (nat_lit 8566577561599) (ec60404_4710_1_6437 j D R z m (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_2554 ec60404_4710_1_2676 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1291 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6141 j D R z m) (ec60404_4710_1_6924 j D R z m)) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1540 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6285 j D R z m) (ec60404_4710_1_6816 j D R z m)) (ec60404_4710_1_5696 j m)))

private theorem ec60404_4710_1_7715 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4177 ec60404_4710_1_4130) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4177 ec60404_4710_1_4130 Bool.false Bool.false (ec60404_4710_1_6443 j D R z m ec60404_4710_1_4167 Bool.false (nat_lit 8566577561599) (ec60404_4710_1_6437 j D R z m (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) ec60404_4710_1_2697 ec60404_4710_1_3787 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1540 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6285 j D R z m) (ec60404_4710_1_6816 j D R z m)) (ec60404_4710_1_6438 j D R z m (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m) ec60404_4710_1_2744 ec60404_4710_1_2755 (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1584 (ec60404_4710_1_940 j) (ec60404_4710_1_6314 j D R z m) (ec60404_4710_1_6791 j D R z m)) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1626 (ec60404_4710_1_5347 m) (ec60404_4710_1_6337 j D R z m) (ec60404_4710_1_6764 j D R z m))) (ec60404_4710_1_6691 j hj m))) (ec60404_4710_1_6443 j D R z m ec60404_4710_1_4120 Bool.false (nat_lit 8566446489599) (ec60404_4710_1_6442 j D R z m (ec60404_4710_1_5454 z m) (ec60404_4710_1_5463 z m) ec60404_4710_1_3756 ec60404_4710_1_2580 (ec60404_4710_1_6436 j D R z m (ec60404_4710_1_4958 z) (ec60404_4710_1_5395 m) ec60404_4710_1_2628 ec60404_4710_1_2783 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1439 (ec60404_4710_1_4958 z) (ec60404_4710_1_6236 j D R z m) (ec60404_4710_1_6866 j D R z m)) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1693 (ec60404_4710_1_5395 m) (ec60404_4710_1_6386 j D R z m) (ec60404_4710_1_6731 j D R z m))) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1335 (ec60404_4710_1_5463 z m) (ec60404_4710_1_6181 j D R z m) (ec60404_4710_1_6905 j D R z m)) (ec60404_4710_1_6129 j D R z genericMarker m genericMarker_1)))

private theorem ec60404_4710_1_7746 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5347 m) (ec60404_4710_1_5337 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2766 ec60404_4710_1_3045) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_5347 m) (ec60404_4710_1_5337 m) ec60404_4710_1_2766 ec60404_4710_1_3045 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1626 (ec60404_4710_1_5347 m) (ec60404_4710_1_6337 j D R z m) (ec60404_4710_1_6764 j D R z m)) (ec60404_4710_1_7613 j D R z m)

private theorem ec60404_4710_1_7756 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3775 ec60404_4710_1_3812) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_3775 ec60404_4710_1_3812 Bool.true Bool.true (ec60404_4710_1_6363 j D R z m ec60404_4710_1_3749 Bool.true (nat_lit 3276799) (ec60404_4710_1_6358 j D R z m (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_2368 ec60404_4710_1_3015 (ec60404_4710_1_6376 j D R z m (ec60404_4710_1_5321 m) ec60404_4710_1_2328 (nat_lit 65536) (ec60404_4710_1_6344 j D R z m ec60404_4710_1_1274 (ec60404_4710_1_5321 m) (ec60404_4710_1_6137 j D R z m) (ec60404_4710_1_6756 j D R z m))) (ec60404_4710_1_6373 j D R z m (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_2272 ec60404_4710_1_1625 (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1244 (ec60404_4710_1_5231 m) (ec60404_4710_1_6110 j D R z m) (ec60404_4710_1_6776 j D R z m)) (ec60404_4710_1_6984 j D R z m)) (ec60404_4710_1_6020 j D R z m genericMarker))) (ec60404_4710_1_6363 j D R z m ec60404_4710_1_3789 Bool.true (nat_lit 214748364799) (ec60404_4710_1_6358 j D R z m (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_2398 ec60404_4710_1_3031 (ec60404_4710_1_6376 j D R z m (ec60404_4710_1_5382 m) ec60404_4710_1_2353 (nat_lit 65536) (ec60404_4710_1_6344 j D R z m ec60404_4710_1_1317 (ec60404_4710_1_5382 m) (ec60404_4710_1_6172 j D R z m) (ec60404_4710_1_6734 j D R z m))) (ec60404_4710_1_6373 j D R z m (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_2312 ec60404_4710_1_1625 (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1274 (ec60404_4710_1_5321 m) (ec60404_4710_1_6137 j D R z m) (ec60404_4710_1_6756 j D R z m)) (ec60404_4710_1_6984 j D R z m)) (ec60404_4710_1_6073 j D R z m genericMarker)))

private theorem ec60404_4710_1_7769 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_4545 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_4398 ec60404_4710_1_4545) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_4398 ec60404_4710_1_4545 Bool.true Bool.true (ec60404_4710_1_7756 j D R z m genericMarker)

private theorem ec60404_4710_1_7772 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3793 ec60404_4710_1_3622) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_3793 ec60404_4710_1_3622 Bool.false Bool.false (ec60404_4710_1_6401 j D R z m ec60404_4710_1_3765 Bool.false (nat_lit 26214399) (ec60404_4710_1_6396 j D R z m (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) ec60404_4710_1_2070 ec60404_4710_1_3236 (ec60404_4710_1_6383 j D R z m ec60404_4710_1_1034 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5985 j D R z m) (ec60404_4710_1_6833 j D R z m)) (ec60404_4710_1_6393 j D R z m (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m) ec60404_4710_1_2172 ec60404_4710_1_2194 (ec60404_4710_1_6389 j D R z m ec60404_4710_1_1151 (ec60404_4710_1_940 j) (ec60404_4710_1_6059 j D R z m) (ec60404_4710_1_6800 j D R z m)) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_1185 (ec60404_4710_1_5347 m) (ec60404_4710_1_6075 j D R z m) (ec60404_4710_1_6782 j D R z m))) (ec60404_4710_1_6691 j hj m))) (ec60404_4710_1_7135 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_7781 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3367 ec60404_4710_1_3975) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_3367 ec60404_4710_1_3975 Bool.true Bool.false (ec60404_4710_1_6363 j D R z m ec60404_4710_1_3338 Bool.true (nat_lit 14073748835532799) (ec60404_4710_1_6358 j D R z m (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) ec60404_4710_1_2179 ec60404_4710_1_2369 (ec60404_4710_1_6344 j D R z m ec60404_4710_1_1123 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6031 j z m) (ec60404_4710_1_6812 j D R z m)) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1317 (ec60404_4710_1_5382 m) (ec60404_4710_1_6172 j D R z m) (ec60404_4710_1_6734 j D R z m)) (ec60404_4710_1_6008 j D R z m genericMarker))) (ec60404_4710_1_7473 j D R z m)

private theorem ec60404_4710_1_7866 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2476 ec60404_4710_1_3270) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_2476 ec60404_4710_1_3270 (ec60404_4710_1_6444 j D R z m (ec60404_4710_1_5382 m) ec60404_4710_1_2439 (nat_lit 65536) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1125 (ec60404_4710_1_5382 m) (ec60404_4710_1_5992 j D R z m) (ec60404_4710_1_6979 j D R z m))) (ec60404_4710_1_7457 j D R z m)

private theorem ec60404_4710_1_7869 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2476 ec60404_4710_1_3270) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7866 j D R z m (ec60404_4710_1_6073 j D R z m genericMarker)

private theorem ec60404_4710_1_7892 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_3491 ec60404_4710_1_3949) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_3491 ec60404_4710_1_3949 Bool.true Bool.true (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3462 Bool.true (nat_lit 107374182399) (ec60404_4710_1_6190 j D R z m ec60404_4710_1_364 ec60404_4710_1_1725 ec60404_4710_1_1673 ec60404_4710_1_2899 (ec60404_4710_1_6186 j D R z m ec60404_4710_1_44 ec60404_4710_1_364 ec60404_4710_1_545 (ec60404_4710_1_6871 j D R z m)) (ec60404_4710_1_6197 j D R z m ec60404_4710_1_1080 ec60404_4710_1_1086 ec60404_4710_1_2022 ec60404_4710_1_1743 (ec60404_4710_1_6185 j D R z m ec60404_4710_1_905 ec60404_4710_1_1080 (ec60404_4710_1_5810 z m) (ec60404_4710_1_6811 j D R z m)) (ec60404_4710_1_6198 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1732 (nat_lit 1) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_144 ec60404_4710_1_1001 ec60404_4710_1_1096 (ec60404_4710_1_6865 j D R z m)))) ec60404_4710_1_4749)) (ec60404_4710_1_7206 j D R z genericMarker m)

private theorem ec60404_4710_1_7896 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 561410637142425599)) ec60404_4710_1_3883) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3883 Bool.true (nat_lit 561410637142425599) (ec60404_4710_1_7869 j D R z m genericMarker)

private theorem ec60404_4710_1_7903 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4359 ec60404_4710_1_4374) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_4359 ec60404_4710_1_4374 Bool.false Bool.false (ec60404_4710_1_6191 j D R z m ec60404_4710_1_3940 ec60404_4710_1_3186 Bool.false Bool.false (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3936 Bool.false (nat_lit 24) (ec60404_4710_1_6195 j D R z m (ec60404_4710_1_5284 m) (ec60404_4710_1_5283 m) ec60404_4710_1_2242 ec60404_4710_1_3509 (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1169 (ec60404_4710_1_5284 m) (ec60404_4710_1_5973 j D R z m) (ec60404_4710_1_6753 j D R z m)) (ec60404_4710_1_6218 j D R z m ec60404_4710_1_382 ec60404_4710_1_2406 ec60404_4710_1_2498 (ec60404_4710_1_6711 j D R z m) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_1483 ec60404_4710_1_382 (ec60404_4710_1_6166 j D R z m) (ec60404_4710_1_6188 j D R z m))) (ec60404_4710_1_5236 m))) (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3149 Bool.false (nat_lit 49) (ec60404_4710_1_6195 j D R z m (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) ec60404_4710_1_2390 ec60404_4710_1_1746 (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1382 (ec60404_4710_1_5213 m) (ec60404_4710_1_6115 j D R z m) (ec60404_4710_1_6680 j D R z m)) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_334 (ec60404_4710_1_995 m) ec60404_4710_1_1848 (ec60404_4710_1_6855 j D R z m)) (ec60404_4710_1_238 m)))) (ec60404_4710_1_7384 j D R z m)

private theorem ec60404_4710_1_7905 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2457 ec60404_4710_1_3245) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_2457 ec60404_4710_1_3245 (ec60404_4710_1_6444 j D R z m (ec60404_4710_1_5321 m) ec60404_4710_1_2416 (nat_lit 65536) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1085 (ec60404_4710_1_5321 m) (ec60404_4710_1_5947 j D R z m) (ec60404_4710_1_6987 j D R z m))) (ec60404_4710_1_7476 j D R z m)

private theorem ec60404_4710_1_7908 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2457 ec60404_4710_1_3245) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7905 j D R z m (ec60404_4710_1_6020 j D R z m genericMarker)

private theorem ec60404_4710_1_7929 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_3677 ec60404_4710_1_4399) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_3677 ec60404_4710_1_4399 Bool.true Bool.true (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3653 Bool.true (nat_lit 8112963841460668169578900514406399) (ec60404_4710_1_6190 j D R z m (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_2185 ec60404_4710_1_2897 (ec60404_4710_1_6194 j D R z m (ec60404_4710_1_4948 z) ec60404_4710_1_2167 (nat_lit 65536) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1072 (ec60404_4710_1_4948 z) (ec60404_4710_1_5896 z m) (ec60404_4710_1_6780 j D R z m))) (ec60404_4710_1_6197 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_2139 ec60404_4710_1_1650 (ec60404_4710_1_6185 j D R z m ec60404_4710_1_1002 (ec60404_4710_1_4928 z) (ec60404_4710_1_5875 z m) (ec60404_4710_1_6792 j D R z m)) (ec60404_4710_1_6896 j D R z m)) (ec60404_4710_1_5313 j D R z genericMarker))) (ec60404_4710_1_7340 j D R z m genericMarker_1)

private theorem ec60404_4710_1_7933 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_2965 ec60404_4710_1_3862) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_2965 ec60404_4710_1_3862 Bool.true Bool.false (ec60404_4710_1_6363 j D R z m ec60404_4710_1_2929 Bool.true (nat_lit 16225927682921336339167035208499199) (ec60404_4710_1_6358 j D R z m ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_1675 ec60404_4710_1_2157 (ec60404_4710_1_6376 j D R z m ec60404_4710_1_232 ec60404_4710_1_1593 (nat_lit 18446744073709551616) (ec60404_4710_1_6344 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1197262141301475670658044678257689099105142062999145200)) (ec60404_4710_1_6965 j D R z m))) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1064 (ec60404_4710_1_4948 z) (ec60404_4710_1_6019 j z m) (ec60404_4710_1_6829 j D R z m)) (ec60404_4710_1_5326 j D R z genericMarker))) (ec60404_4710_1_7322 j D hj R z m)

private theorem ec60404_4710_1_7934 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 8566446489599)) ec60404_4710_1_3866) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3866 Bool.true (nat_lit 8566446489599) (ec60404_4710_1_7908 j D R z m genericMarker)

private theorem ec60404_4710_1_7940 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_4496 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_4279 ec60404_4710_1_4496) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_4279 ec60404_4710_1_4496 Bool.true Bool.true (ec60404_4710_1_7933 j D hj R z genericMarker m)

private theorem ec60404_4710_1_7942 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_3894 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3879 ec60404_4710_1_3894) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3879 ec60404_4710_1_3894 Bool.true Bool.true (ec60404_4710_1_7934 j D R z m genericMarker)

private theorem ec60404_4710_1_7966 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_3507 ec60404_4710_1_3738) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_3507 ec60404_4710_1_3738 Bool.true Bool.true (ec60404_4710_1_6273 j D R z m ec60404_4710_1_2988 ec60404_4710_1_1546 Bool.true Bool.true (ec60404_4710_1_6269 j D R z m ec60404_4710_1_2947 Bool.true (nat_lit 24) (ec60404_4710_1_6266 j D R z m (ec60404_4710_1_5237 j D R) (ec60404_4710_1_4928 z) ec60404_4710_1_1947 ec60404_4710_1_1990 (ec60404_4710_1_6255 j D R z m ec60404_4710_1_975 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5972 j z m) (ec60404_4710_1_6789 j D R z m)) (ec60404_4710_1_6788 j D R z m) (ec60404_4710_1_5322 j D R z genericMarker))) (ec60404_4710_1_6269 j D R z m ec60404_4710_1_1473 Bool.true (nat_lit 1362724365022201115061251494379519) (ec60404_4710_1_6266 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_1441 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6262 j D R z m)) (ec60404_4710_1_6902 j D R z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec60404_4710_1_7339 j D R z m)

private theorem ec60404_4710_1_7970 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) ec60404_4710_1_4522 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_4336 ec60404_4710_1_4522) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_4336 ec60404_4710_1_4522 Bool.true Bool.true (ec60404_4710_1_7966 j D R z genericMarker m)

private theorem ec60404_4710_1_8011 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_3932 ec60404_4710_1_4105) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_3932 ec60404_4710_1_4105 Bool.false Bool.true (ec60404_4710_1_6273 j D R z m ec60404_4710_1_2906 ec60404_4710_1_3017 Bool.false Bool.false (ec60404_4710_1_6269 j D R z m ec60404_4710_1_2868 Bool.false (nat_lit 26214399) (ec60404_4710_1_6277 j D R z m (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_2049 ec60404_4710_1_1696 (ec60404_4710_1_6278 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_1996 (nat_lit 43) (ec60404_4710_1_6255 j D R z m ec60404_4710_1_1036 (ec60404_4710_1_4928 z) (ec60404_4710_1_6004 j D R z m) (ec60404_4710_1_6775 j D R z m))) (ec60404_4710_1_6263 j D R z m ec60404_4710_1_580 (ec60404_4710_1_4958 z) (ec60404_4710_1_5803 j z m) (ec60404_4710_1_6844 j D R z m)) (ec60404_4710_1_4988 z))) (ec60404_4710_1_6269 j D R z m ec60404_4710_1_2984 Bool.false (nat_lit 26214399) (ec60404_4710_1_6277 j D R z m (ec60404_4710_1_5361 m) (ec60404_4710_1_5395 m) ec60404_4710_1_1757 ec60404_4710_1_2154 (ec60404_4710_1_6255 j D R z m ec60404_4710_1_758 (ec60404_4710_1_5361 m) (ec60404_4710_1_5834 j z m) (ec60404_4710_1_6830 j D R z m)) (ec60404_4710_1_6263 j D R z m ec60404_4710_1_1210 (ec60404_4710_1_5395 m) (ec60404_4710_1_6119 j D R z m) (ec60404_4710_1_6703 j D R z m)) (ec60404_4710_1_5892 m)))) (ec60404_4710_1_7330 j D R z genericMarker m)

private theorem ec60404_4710_1_8028 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2852 ec60404_4710_1_3762) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_2852 ec60404_4710_1_3762 Bool.true Bool.false (ec60404_4710_1_6401 j D R z m ec60404_4710_1_2821 Bool.true (nat_lit 73873435852799) (ec60404_4710_1_6394 j D R z m ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_1596 ec60404_4710_1_2019 (ec60404_4710_1_6398 j D R z m ec60404_4710_1_232 ec60404_4710_1_1541 (nat_lit 18446744073709551616) (ec60404_4710_1_6383 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5450897460088804465268407815372900)) (ec60404_4710_1_6956 j D R z m))) (ec60404_4710_1_6389 j D R z m ec60404_4710_1_964 (ec60404_4710_1_4948 z) (ec60404_4710_1_5970 j D R z m) (ec60404_4710_1_6849 j D R z m)) (ec60404_4710_1_5326 j D R z genericMarker))) (ec60404_4710_1_7424 j D hj R z m)

private theorem ec60404_4710_1_8048 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_4539 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_4197 ec60404_4710_1_4539) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_4197 ec60404_4710_1_4539 Bool.true Bool.true (ec60404_4710_1_8028 j D hj R z genericMarker m)

private theorem ec60404_4710_1_8066 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2294 ec60404_4710_1_3122) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_2294 ec60404_4710_1_3122 (ec60404_4710_1_6444 j D R z m (ec60404_4710_1_4948 z) ec60404_4710_1_2232 (nat_lit 65536) (ec60404_4710_1_6432 j D R z m ec60404_4710_1_871 (ec60404_4710_1_4948 z) (ec60404_4710_1_5791 j D R z m) (ec60404_4710_1_7008 j D R z m))) (ec60404_4710_1_7555 j D R z m)

private theorem ec60404_4710_1_8067 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2294 ec60404_4710_1_3122) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_8066 j D R z m (ec60404_4710_1_5313 j D R z genericMarker)

private theorem ec60404_4710_1_8083 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3580 ec60404_4710_1_3609) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7291 j D R z genericMarker m (ec60404_4710_1_7176 j D R z m genericMarker_1)

private theorem ec60404_4710_1_8087 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 647262396476533932404584478452940799)) ec60404_4710_1_3791) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3791 Bool.true (nat_lit 647262396476533932404584478452940799) (ec60404_4710_1_8067 j D R z genericMarker m)

private theorem ec60404_4710_1_8091 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4024 ec60404_4710_1_4175) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_4024 ec60404_4710_1_4175 Bool.true Bool.true (ec60404_4710_1_6191 j D R z m ec60404_4710_1_3846 ec60404_4710_1_1740 Bool.true Bool.true (ec60404_4710_1_6196 j D R z m ec60404_4710_1_3832 Bool.true (nat_lit 24) (ec60404_4710_1_6190 j D R z m (ec60404_4710_1_5343 m) (ec60404_4710_1_5271 m) ec60404_4710_1_2491 ec60404_4710_1_3102 (ec60404_4710_1_6194 j D R z m (ec60404_4710_1_5257 m) ec60404_4710_1_2454 (nat_lit 65536) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_1422 (ec60404_4710_1_5257 m) (ec60404_4710_1_6138 j D R z m) (ec60404_4710_1_6528 j D R z m))) (ec60404_4710_1_6218 j D R z m ec60404_4710_1_379 ec60404_4710_1_2406 ec60404_4710_1_1650 (ec60404_4710_1_6711 j D R z m) (ec60404_4710_1_6896 j D R z m)) (ec60404_4710_1_5437 m))) (ec60404_4710_1_6196 j D R z m ec60404_4710_1_1627 Bool.true (nat_lit 9807971461541688684986231993317053810506041712504938168294) (ec60404_4710_1_6190 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_1585 (ec60404_4710_1_6192 j D R z m) (ec60404_4710_1_6886 j D R z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec60404_4710_1_7423 j D R z m genericMarker)

private theorem ec60404_4710_1_8102 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_4365 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_4308 ec60404_4710_1_4365) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_4308 ec60404_4710_1_4365 Bool.true Bool.false (ec60404_4710_1_8083 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8105 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) ec60404_4710_1_4627 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4542 ec60404_4710_1_4627) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_4542 ec60404_4710_1_4627 Bool.true Bool.false (ec60404_4710_1_8091 j D R z m genericMarker)

private theorem ec60404_4710_1_8115 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4454 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3808 ec60404_4710_1_4454) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3808 ec60404_4710_1_4454 Bool.true Bool.true (ec60404_4710_1_8087 j D R z genericMarker m)

private theorem ec60404_4710_1_8119 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2246 ec60404_4710_1_3105) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6439 j D R z m (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) ec60404_4710_1_2246 ec60404_4710_1_3105 (ec60404_4710_1_6464 j D R z m (nat_lit 65536) (ec60404_4710_1_7018 j D R z m)) (ec60404_4710_1_7583 j D R z m)

private theorem ec60404_4710_1_8120 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2246 ec60404_4710_1_3105) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_8119 j D R z m (ec60404_4710_1_4966 z)

private theorem ec60404_4710_1_8123 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3717 ec60404_4710_1_3676) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7095 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_7371 j D hj R z m)

private theorem ec60404_4710_1_8128 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3648 ec60404_4710_1_3675) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7290 j D R z m (ec60404_4710_1_7230 j D R z genericMarker m)

private theorem ec60404_4710_1_8131 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 9876440375923674505679567279874)) ec60404_4710_1_3758) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3758 Bool.true (nat_lit 9876440375923674505679567279874) (ec60404_4710_1_8120 j D R z m)

private theorem ec60404_4710_1_8229 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3553 ec60404_4710_1_3992) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7327 j D R z genericMarker m (ec60404_4710_1_7289 j D R z m)

private theorem ec60404_4710_1_8249 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_4572 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_4419 ec60404_4710_1_4572) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_4419 ec60404_4710_1_4572 Bool.true Bool.false (ec60404_4710_1_8229 j D R z genericMarker m)

private theorem ec60404_4710_1_8274 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3111 ec60404_4710_1_3638) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7597 j D R z m (ec60404_4710_1_6443 j D R z m ec60404_4710_1_3614 Bool.false (nat_lit 8566446489599) (ec60404_4710_1_6442 j D R z m (ec60404_4710_1_5463 z m) (ec60404_4710_1_5411 z m) ec60404_4710_1_2587 ec60404_4710_1_2510 (ec60404_4710_1_6432 j D R z m ec60404_4710_1_1335 (ec60404_4710_1_5463 z m) (ec60404_4710_1_6181 j D R z m) (ec60404_4710_1_6905 j D R z m)) (ec60404_4710_1_6434 j D R z m ec60404_4710_1_1234 (ec60404_4710_1_5411 z m) (ec60404_4710_1_6084 j D R z m) (ec60404_4710_1_6940 j D R z m)) (ec60404_4710_1_5997 z m)))

private theorem ec60404_4710_1_8315 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2058 ec60404_4710_1_3051) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_2058 ec60404_4710_1_3051 Bool.true Bool.true (ec60404_4710_1_6443 j D R z m ec60404_4710_1_2001 Bool.true (nat_lit 782492223166122850399502490473302057816328105881190014648319) (ec60404_4710_1_6439 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_1946 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6435 j D R z m)) (ec60404_4710_1_7045 j D R z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec60404_4710_1_7672 j D R z m)

private theorem ec60404_4710_1_8332 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3328 ec60404_4710_1_3515) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7510 j D R z m genericMarker_1 (ec60404_4710_1_7247 j D R z genericMarker m)

private theorem ec60404_4710_1_8343 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4495 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4204 ec60404_4710_1_4495) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4204 ec60404_4710_1_4495 Bool.true Bool.true (ec60404_4710_1_8332 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8366 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_4304 ec60404_4710_1_4042) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7438 j D R z m genericMarker_1 (ec60404_4710_1_7383 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8373 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) ec60404_4710_1_4601 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_4566 ec60404_4710_1_4601) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_4566 ec60404_4710_1_4601 Bool.true Bool.true (ec60404_4710_1_8366 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8432 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3185 ec60404_4710_1_4185) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7581 j D R z genericMarker m (ec60404_4710_1_7354 j D hj R z m)

private theorem ec60404_4710_1_8493 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3452 ec60404_4710_1_4339) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7313 j D R z m genericMarker (ec60404_4710_1_7711 j D R z m)

private theorem ec60404_4710_1_8503 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3115 ec60404_4710_1_4355) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_3115 ec60404_4710_1_4355 Bool.false Bool.true (ec60404_4710_1_6363 j D R z m ec60404_4710_1_3059 Bool.false (nat_lit 14073748835532799) (ec60404_4710_1_6371 j D R z m (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) ec60404_4710_1_1859 ec60404_4710_1_2201 (ec60404_4710_1_6376 j D R z m (ec60404_4710_1_4896 z) ec60404_4710_1_1809 (nat_lit 1048576) (ec60404_4710_1_6344 j D R z m ec60404_4710_1_409 (ec60404_4710_1_4896 z) (ec60404_4710_1_5738 j z m) (ec60404_4710_1_6920 j D R z m))) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_1123 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6031 j z m) (ec60404_4710_1_6812 j D R z m)) (ec60404_4710_1_5268 j D R z))) (ec60404_4710_1_8128 j D R z genericMarker m)

private theorem ec60404_4710_1_8562 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3917 ec60404_4710_1_4377) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7548 j D R z m (ec60404_4710_1_7689 j D R z m)

private theorem ec60404_4710_1_8571 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3724 ec60404_4710_1_4363) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7091 j D R z m genericMarker_1 (ec60404_4710_1_8123 j D hj R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8589 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4196 ec60404_4710_1_4558) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7389 j D R z m (ec60404_4710_1_7929 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8591 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) ec60404_4710_1_4631 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4674 ec60404_4710_1_4631) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_4674 ec60404_4710_1_4631 Bool.true Bool.true (ec60404_4710_1_8589 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8593 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3579 ec60404_4710_1_3779) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7193 j D R z m (ec60404_4710_1_8131 j D R z m)

private theorem ec60404_4710_1_8608 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_3356 ec60404_4710_1_4389) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7594 j D R z m (ec60404_4710_1_7781 j D R z m genericMarker)

private theorem ec60404_4710_1_8613 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_4626 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_4533 ec60404_4710_1_4626) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_4533 ec60404_4710_1_4626 Bool.true Bool.true (ec60404_4710_1_8608 j D R z m genericMarker)

private theorem ec60404_4710_1_8616 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3945 ec60404_4710_1_4559) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7692 j D R z m genericMarker_1 (ec60404_4710_1_7715 j D hj R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8627 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4354 ec60404_4710_1_4390) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7585 j D R z m genericMarker_1 (ec60404_4710_1_7892 j D R z genericMarker m)

private theorem ec60404_4710_1_8634 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3567 ec60404_4710_1_4190) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7209 j D R z m (ec60404_4710_1_8274 j D R z m)

private theorem ec60404_4710_1_8638 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4621 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4486 ec60404_4710_1_4621) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4486 ec60404_4710_1_4621 Bool.false Bool.true (ec60404_4710_1_8634 j D R z m)

private theorem ec60404_4710_1_8732 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3879 ec60404_4710_1_3894) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7942 j D R z m genericMarker (ec60404_4710_1_7896 j D R z m genericMarker)

private theorem ec60404_4710_1_8736 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3213 ec60404_4710_1_3683) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7518 j D R z genericMarker m (ec60404_4710_1_8315 j D R z m)

private theorem ec60404_4710_1_8740 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4523 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4244 ec60404_4710_1_4523) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4244 ec60404_4710_1_4523 Bool.true Bool.true (ec60404_4710_1_8736 j D R z genericMarker m)

private theorem ec60404_4710_1_8741 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_4308 ec60404_4710_1_4365) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8102 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_7772 j D hj R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8745 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_4663 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_4618 ec60404_4710_1_4663) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_4618 ec60404_4710_1_4663 Bool.true Bool.true (ec60404_4710_1_8741 j D hj R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8787 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_4336 ec60404_4710_1_4522) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7970 j D R z genericMarker m (ec60404_4710_1_8011 j D R z genericMarker m)

private theorem ec60404_4710_1_8790 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4542 ec60404_4710_1_4627) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8105 j D R z m genericMarker (ec60404_4710_1_7903 j D R z m)

private theorem ec60404_4710_1_8792 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) ec60404_4710_1_4724 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add ec60404_4710_1_4668 ec60404_4710_1_4724) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6273 j D R z m ec60404_4710_1_4668 ec60404_4710_1_4724 Bool.true Bool.true (ec60404_4710_1_8787 j D R z genericMarker m)

private theorem ec60404_4710_1_8796 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) ec60404_4710_1_4754 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4732 ec60404_4710_1_4754) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6191 j D R z m ec60404_4710_1_4732 ec60404_4710_1_4754 Bool.true Bool.true (ec60404_4710_1_8790 j D R z m genericMarker)

private theorem ec60404_4710_1_8800 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_4017 ec60404_4710_1_4501) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7373 j D R z m (ec60404_4710_1_8503 j D R z genericMarker m)

private theorem ec60404_4710_1_8834 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4016 ec60404_4710_1_4442) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7657 j D hj R z m (ec60404_4710_1_8432 j D hj R z genericMarker m)

private theorem ec60404_4710_1_8841 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4639 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4610 ec60404_4710_1_4639) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4610 ec60404_4710_1_4639 Bool.true Bool.true (ec60404_4710_1_8834 j D hj R z genericMarker m)

private theorem ec60404_4710_1_8888 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4361 ec60404_4710_1_4360) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7568 j D R z m (ec60404_4710_1_8593 j D R z m)

private theorem ec60404_4710_1_8904 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_4398 ec60404_4710_1_4545) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7769 j D R z m genericMarker_1 (ec60404_4710_1_8571 j D hj R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8908 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_4645 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_4687 ec60404_4710_1_4645) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_4687 ec60404_4710_1_4645 Bool.true Bool.true (ec60404_4710_1_8904 j D hj R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8975 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_4419 ec60404_4710_1_4572) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_8249 j D R z genericMarker m (ec60404_4710_1_8562 j D R z m)

private theorem ec60404_4710_1_8977 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_4750 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_4696 ec60404_4710_1_4750) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_4696 ec60404_4710_1_4750 Bool.true Bool.true (ec60404_4710_1_8975 j D R z genericMarker m)

private theorem ec60404_4710_1_9029 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3808 ec60404_4710_1_4454) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8115 j D R z genericMarker m (ec60404_4710_1_8732 j D R z m genericMarker_1)

private theorem ec60404_4710_1_9031 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4648 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4588 ec60404_4710_1_4648) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4588 ec60404_4710_1_4648 Bool.true Bool.false (ec60404_4710_1_9029 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9071 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4674 ec60404_4710_1_4631) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8591 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_8627 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9079 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4244 ec60404_4710_1_4523) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8740 j D R z genericMarker m (ec60404_4710_1_8493 j D R z m genericMarker_1)

private theorem ec60404_4710_1_9082 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4713 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4651 ec60404_4710_1_4713) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4651 ec60404_4710_1_4713 Bool.true Bool.true (ec60404_4710_1_9079 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9121 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_4533 ec60404_4710_1_4626) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8613 j D R z m genericMarker_1 (ec60404_4710_1_8800 j D R z genericMarker m)

private theorem ec60404_4710_1_9122 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) ec60404_4710_1_4764 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add ec60404_4710_1_4727 ec60404_4710_1_4764) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6375 j D R z m ec60404_4710_1_4727 ec60404_4710_1_4764 Bool.true Bool.true (ec60404_4710_1_9121 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9146 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4486 ec60404_4710_1_4621) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_8638 j D R z m (ec60404_4710_1_8888 j D R z m)

private theorem ec60404_4710_1_9162 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4588 ec60404_4710_1_4648) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_9031 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_8616 j D hj R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9163 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4739 ec60404_4710_1_4742) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4739 ec60404_4710_1_4742 Bool.true Bool.true (ec60404_4710_1_9162 j D hj R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9184 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6184 j D R z m) (Nat.add ec60404_4710_1_4732 ec60404_4710_1_4754) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8796 j D R z m genericMarker_1 (ec60404_4710_1_9071 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9194 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_5284 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_995 m)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_1534 (ec60404_4710_1_6177 j D R z m) (Nat.add ec60404_4710_1_4732 ec60404_4710_1_4754) (ec60404_4710_1_5284 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_995 m)) (ec60404_4710_1_1559 ec60404_4710_1_1169) (Nat.mul (nat_lit 2) ec60404_4710_1_1786) (ec60404_4710_1_6185 j D R z m ec60404_4710_1_1169 (ec60404_4710_1_5284 m) (ec60404_4710_1_5973 j D R z m) (ec60404_4710_1_6753 j D R z m)) (ec60404_4710_1_6194 j D R z m (ec60404_4710_1_995 m) ec60404_4710_1_1786 (nat_lit 2) (ec60404_4710_1_6186 j D R z m ec60404_4710_1_334 (ec60404_4710_1_995 m) ec60404_4710_1_1848 (ec60404_4710_1_6855 j D R z m))) (nat_lit 24) (@Eq.refl Bool Bool.true) (ec60404_4710_1_9184 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9197 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_5284 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec60404_4710_1_995 m)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_222 (ec60404_4710_1_5284 m) (ec60404_4710_1_995 m) (ec60404_4710_1_6686 m) (ec60404_4710_1_9194 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9210 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_2199 ec60404_4710_1_2677) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7218 j D R z m (ec60404_4710_1_9197 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9211 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3564) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6401 j D R z m ec60404_4710_1_3564 Bool.true (nat_lit 26214399) (ec60404_4710_1_9210 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9212 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) ec60404_4710_1_4379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add ec60404_4710_1_3582 ec60404_4710_1_4379) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6399 j D R z m ec60404_4710_1_3582 ec60404_4710_1_4379 Bool.true Bool.false (ec60404_4710_1_9211 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9221 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_2766 ec60404_4710_1_3045) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7746 j D R z m (ec60404_4710_1_9197 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9222 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.mul (Nat.succ (nat_lit 8566577561599)) ec60404_4710_1_3888) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6443 j D R z m ec60404_4710_1_3888 Bool.true (nat_lit 8566577561599) (ec60404_4710_1_9221 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9223 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_3989 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_3902 ec60404_4710_1_3989) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_3902 ec60404_4710_1_3989 Bool.true Bool.false (ec60404_4710_1_9222 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9241 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4651 ec60404_4710_1_4713) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_9082 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_9146 j D R z m)

private theorem ec60404_4710_1_9242 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) ec60404_4710_1_4797 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6435 j D R z m) (Nat.add ec60404_4710_1_4775 ec60404_4710_1_4797) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6440 j D R z m ec60404_4710_1_4775 ec60404_4710_1_4797 Bool.true Bool.true (ec60404_4710_1_9241 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9454 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5426 j m) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_6991 j hj m

private theorem ec60404_4710_1_9468 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1394 ec60404_4710_1_46) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6895 j D R z m

private theorem ec60404_4710_1_9469 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268407815372900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268407815372900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1505 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6389 j D R z m

private theorem ec60404_4710_1_9470 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6267 j D R z m

private theorem ec60404_4710_1_9471 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6376 j D R z m

private theorem ec60404_4710_1_9472 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268407815372900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268407815372900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1505 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6383 j D R z m

private theorem ec60404_4710_1_9474 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6273 j D R z m

private theorem ec60404_4710_1_9476 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268406452224100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268406452224100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1394 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6263 j D R z m

private theorem ec60404_4710_1_9477 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6401 j D R z m

private theorem ec60404_4710_1_9479 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5325 j D R z genericMarker

private theorem ec60404_4710_1_9481 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec60404_4710_1_1001) (Nat.mul (nat_lit 8) ec60404_4710_1_1581) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6967 j D R z m

private theorem ec60404_4710_1_9484 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6363 j D R z m

private theorem ec60404_4710_1_9487 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6375 j D R z m

private theorem ec60404_4710_1_9489 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268406452224100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268406452224100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1394 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6255 j D R z m

private theorem ec60404_4710_1_9490 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6393 j D R z m

private theorem ec60404_4710_1_9491 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1197262141301475670658044678257689099105142062999145200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1197262141301475670658044678257689099105142062999145200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1535 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6344 j D R z m

private theorem ec60404_4710_1_9492 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) ec60404_4710_1_1001 ec60404_4710_1_1496 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001) (Nat.mul n ec60404_4710_1_1496) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6290 j D R z m

private theorem ec60404_4710_1_9493 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6397 j D R z m

private theorem ec60404_4710_1_9494 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6269 j D R z m

private theorem ec60404_4710_1_9495 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6280 j D R z m

private theorem ec60404_4710_1_9519 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9474 j D R z m

private theorem ec60404_4710_1_9520 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268406452224100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268406452224100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1394 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9476 j D R z m

private theorem ec60404_4710_1_9521 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9495 j D R z m

private theorem ec60404_4710_1_9522 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) ec60404_4710_1_1001 ec60404_4710_1_1496 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001) (Nat.mul n ec60404_4710_1_1496) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9492 j D R z m

private theorem ec60404_4710_1_9523 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9484 j D R z m

private theorem ec60404_4710_1_9524 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9494 j D R z m

private theorem ec60404_4710_1_9525 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1197262141301475670658044678257689099105142062999145200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1197262141301475670658044678257689099105142062999145200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1535 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9491 j D R z m

private theorem ec60404_4710_1_9526 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6352 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9487 j D R z m

private theorem ec60404_4710_1_9531 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268406452224100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268406452224100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1394 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9489 j D R z m

private theorem ec60404_4710_1_9532 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6262 j D R z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6262 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9470 j D R z m

private theorem ec60404_4710_1_9533 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1394 ec60404_4710_1_46) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9468 j D R z m

private theorem ec60404_4710_1_9534 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6352 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9471 j D R z m

private theorem ec60404_4710_1_9537 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_9479 j D R z genericMarker

private theorem ec60404_4710_1_9547 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_9419 j m) (ec60404_4710_1_5248 m) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_9419 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) (ec60404_4710_1_995 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_9419 j m) (ec60404_4710_1_5248 m)) ↦ ec60404_4710_1_158 (nat_lit 3) (ec60404_4710_1_9419 j m) (ec60404_4710_1_995 m) (ec60404_4710_1_6687 j hj m) h

private theorem ec60404_4710_1_9602 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268407815372900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268407815372900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1505 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9472 j D R z m

private theorem ec60404_4710_1_9603 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268407815372900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268407815372900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1505 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9469 j D R z m

private theorem ec60404_4710_1_9604 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9493 j D R z m

private theorem ec60404_4710_1_9605 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6385 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9477 j D R z m

private theorem ec60404_4710_1_9606 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec60404_4710_1_1001) (Nat.mul (nat_lit 8) ec60404_4710_1_1581) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9481 j D R z m

private theorem ec60404_4710_1_9607 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6385 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_9490 j D R z m

private theorem ec60404_4710_1_9611 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) → False :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec60404_4710_1_9419 j m) (ec60404_4710_1_5248 m) (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_9419 j m) (ec60404_4710_1_5248 m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 5450897460088804465268406452224100) ec60404_4710_1_1394 (ec60404_4710_1_6251 j D R z m) (Nat.add ec60404_4710_1_4668 ec60404_4710_1_4724) (ec60404_4710_1_8792 j D R z genericMarker m (ec60404_4710_1_8373 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_9519 j D R z m ec60404_4710_1_4302 ec60404_4710_1_4270 Bool.false Bool.true (ec60404_4710_1_7222 j D hj R z m (ec60404_4710_1_9524 j D R z m ec60404_4710_1_3401 Bool.false (nat_lit 26214399) (ec60404_4710_1_9532 j D R z m (ec60404_4710_1_9512 j m) (ec60404_4710_1_5331 m) ec60404_4710_1_2085 ec60404_4710_1_2594 (ec60404_4710_1_9531 j D R z m ec60404_4710_1_1109 (ec60404_4710_1_9512 j m) (ec60404_4710_1_6041 j D R z m) (ec60404_4710_1_6742 j D R z m)) (ec60404_4710_1_9521 j D R z m (ec60404_4710_1_5232 m) ec60404_4710_1_1063 ec60404_4710_1_1657 ec60404_4710_1_1521 (ec60404_4710_1_9520 j D R z m ec60404_4710_1_516 (ec60404_4710_1_5232 m) (ec60404_4710_1_5739 j z m) (ec60404_4710_1_6852 j D R z m)) (ec60404_4710_1_9522 j D R z m (nat_lit 3) (ec60404_4710_1_9533 j D R z m))) (ec60404_4710_1_9547 j hj m h_1)))) (ec60404_4710_1_9519 j D R z m ec60404_4710_1_3471 ec60404_4710_1_3583 Bool.true Bool.false (ec60404_4710_1_9524 j D R z m ec60404_4710_1_3437 Bool.true (nat_lit 26214399) (ec60404_4710_1_6266 j D R z m (ec60404_4710_1_9514 z m) (ec60404_4710_1_5695 j m) ec60404_4710_1_1580 ec60404_4710_1_2901 (ec60404_4710_1_9531 j D R z m ec60404_4710_1_270 (ec60404_4710_1_9514 z m) (ec60404_4710_1_5536 j m) (ec60404_4710_1_6864 j D R z m)) (ec60404_4710_1_9521 j D R z m (ec60404_4710_1_9516 j m) ec60404_4710_1_1059 ec60404_4710_1_2208 ec60404_4710_1_1524 (ec60404_4710_1_9520 j D R z m ec60404_4710_1_1258 (ec60404_4710_1_9516 j m) (ec60404_4710_1_6147 j D R z m) (ec60404_4710_1_6602 j D R z m)) (ec60404_4710_1_9522 j D R z m (nat_lit 2) (ec60404_4710_1_9533 j D R z m))) (ec60404_4710_1_9549_q847 j D hj hd R hr z genericMarker m genericMarker_1 tiny ht ht' h h_1))) (ec60404_4710_1_9524 j D R z m ec60404_4710_1_3551 Bool.false (nat_lit 26214399) (ec60404_4710_1_9532 j D R z m (ec60404_4710_1_9517 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5332 m) ec60404_4710_1_1086) ec60404_4710_1_2224 ec60404_4710_1_2661 (ec60404_4710_1_9531 j D R z m ec60404_4710_1_1316 (ec60404_4710_1_9517 j m) (ec60404_4710_1_6227 j D R z m) (ec60404_4710_1_6261 j D R z m)) (ec60404_4710_1_9521 j D R z m (ec60404_4710_1_5332 m) ec60404_4710_1_1086 ec60404_4710_1_1824 ec60404_4710_1_1530 (ec60404_4710_1_9520 j D R z m ec60404_4710_1_827 (ec60404_4710_1_5332 m) (ec60404_4710_1_5897 j z m) (ec60404_4710_1_6813 j D R z m)) (ec60404_4710_1_9522 j D R z m (nat_lit 1) (ec60404_4710_1_9533 j D R z m))) (ec60404_4710_1_223 (ec60404_4710_1_9511 j m) (ec60404_4710_1_5224 m) (ec60404_4710_1_9454 j hj m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1197262141301475670658044678257689099105142062999145200) ec60404_4710_1_1535 (ec60404_4710_1_6341 j D R z m) (Nat.add ec60404_4710_1_4727 ec60404_4710_1_4764) (ec60404_4710_1_9511 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_5224 m)) ec60404_4710_1_1709 (Nat.mul (nat_lit 2) ec60404_4710_1_1955) (ec60404_4710_1_6955 j D R z m) (ec60404_4710_1_9534 j D R z m (ec60404_4710_1_5224 m) ec60404_4710_1_1955 (nat_lit 2) (ec60404_4710_1_9525 j D R z m ec60404_4710_1_816 (ec60404_4710_1_5224 m) (ec60404_4710_1_5876 j z m) (ec60404_4710_1_6888 j D R z m))) (nat_lit 49) (@Eq.refl Bool Bool.true) Bool.true (ec60404_4710_1_9122 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_8908 j D hj R z genericMarker m genericMarker_1 (ec60404_4710_1_7940 j D hj R z genericMarker m (ec60404_4710_1_9526 j D R z m ec60404_4710_1_3022 ec60404_4710_1_4345 Bool.true Bool.true (ec60404_4710_1_9523 j D R z m ec60404_4710_1_2979 Bool.true (nat_lit 14757395258967641292799) (ec60404_4710_1_6358 j D R z m (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) ec60404_4710_1_2138 ec60404_4710_1_1830 (ec60404_4710_1_9534 j D R z m (ec60404_4710_1_111 z) ec60404_4710_1_2096 (nat_lit 256) (ec60404_4710_1_9525 j D R z m ec60404_4710_1_963 (ec60404_4710_1_111 z) (ec60404_4710_1_5968 j z m) (ec60404_4710_1_6859 j D R z m))) (ec60404_4710_1_6348 j D R z m ec60404_4710_1_409 (ec60404_4710_1_4896 z) (ec60404_4710_1_5738 j z m) (ec60404_4710_1_6920 j D R z m)) (ec60404_4710_1_9537 j D R z genericMarker))) (ec60404_4710_1_9526 j D R z m ec60404_4710_1_3636 ec60404_4710_1_3674 Bool.false Bool.true (ec60404_4710_1_9523 j D R z m ec60404_4710_1_3613 Bool.false (nat_lit 3276899) (ec60404_4710_1_7239 j D R z m (ec60404_4710_1_9547 j hj m h_1))) (ec60404_4710_1_9523 j D R z m ec60404_4710_1_3656 Bool.true (nat_lit 3276799) (ec60404_4710_1_7136 j D R z m (ec60404_4710_1_9549_q847 j D hj hd R hr z genericMarker m genericMarker_1 tiny ht ht' h h_1)))))))))))))))) (@Eq.refl Bool Bool.true)) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec60404_4710_1_5248 m) (ec60404_4710_1_9419 j m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 5450897460088804465268407815372900) ec60404_4710_1_1505 (ec60404_4710_1_6365 j D R z m) (Nat.add ec60404_4710_1_4696 ec60404_4710_1_4750) (ec60404_4710_1_8977 j D R z genericMarker m (ec60404_4710_1_8745 j D hj R z genericMarker m genericMarker_1 (ec60404_4710_1_8048 j D hj R z genericMarker m (ec60404_4710_1_9212 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_6399 j D R z m ec60404_4710_1_3782 ec60404_4710_1_3716 Bool.false Bool.false (ec60404_4710_1_9605 j D R z m ec60404_4710_1_3759 Bool.false (nat_lit 26214399) (ec60404_4710_1_9604 j D R z m (ec60404_4710_1_9563 z m) (ec60404_4710_1_5694 j m) ec60404_4710_1_2365 ec60404_4710_1_3000 (ec60404_4710_1_9602 j D R z m ec60404_4710_1_1372 (ec60404_4710_1_9563 z m) (ec60404_4710_1_6253 j D R z m) (ec60404_4710_1_6677 j D R z m)) (ec60404_4710_1_9607 j D R z m (ec60404_4710_1_9591 j m) ec60404_4710_1_1079 ec60404_4710_1_2304 ec60404_4710_1_1659 (ec60404_4710_1_9603 j D R z m ec60404_4710_1_1278 (ec60404_4710_1_9591 j m) (ec60404_4710_1_6171 j D R z m) (ec60404_4710_1_6737 j D R z m)) (ec60404_4710_1_9606 j D R z m)) (ec60404_4710_1_9610_q847 j D hj hd R hr z genericMarker m genericMarker_1 tiny ht ht' h h_1))) (ec60404_4710_1_9605 j D R z m ec60404_4710_1_3705 Bool.false (nat_lit 26214399) (ec60404_4710_1_9604 j D R z m (ec60404_4710_1_9588 j m) (ec60404_4710_1_5304 m) ec60404_4710_1_2316 ec60404_4710_1_2894 (ec60404_4710_1_9602 j D R z m ec60404_4710_1_1312 (ec60404_4710_1_9588 j m) (ec60404_4710_1_6232 j D R z m) (ec60404_4710_1_6718 j D R z m)) (ec60404_4710_1_9607 j D R z m (ec60404_4710_1_5231 m) ec60404_4710_1_1079 ec60404_4710_1_2134 ec60404_4710_1_1659 (ec60404_4710_1_9603 j D R z m ec60404_4710_1_1090 (ec60404_4710_1_5231 m) (ec60404_4710_1_6037 j D R z m) (ec60404_4710_1_6814 j D R z m)) (ec60404_4710_1_9606 j D R z m)) (ec60404_4710_1_256 (ec60404_4710_1_9422 j m) (ec60404_4710_1_111 m) (ec60404_4710_1_9454 j hj m) (ec60404_4710_1_7192 j D R z m (ec60404_4710_1_9242 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_9163 j D hj R z genericMarker m genericMarker_1 (ec60404_4710_1_8841 j D hj R z genericMarker m (ec60404_4710_1_8343 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_9223 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_6443 j D R z m ec60404_4710_1_3978 Bool.false (nat_lit 8566446489599) (ec60404_4710_1_7497 j D R z m (ec60404_4710_1_9610_q847 j D hj hd R hr z genericMarker m genericMarker_1 tiny ht ht' h h_1))))))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_9612 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ @Classical.byContradiction (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) (ec60404_4710_1_9611 j D hj hd R hr z genericMarker m genericMarker_1 tiny ht ht')

private theorem ec60404_4710_1_9613 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → ec60404_4710_1_174 (ec60404_4710_1_5865 j D R z m tiny) (ec60404_4710_1_5457 z m) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ @id (ec60404_4710_1_174 (ec60404_4710_1_5865 j D R z m tiny) (ec60404_4710_1_5457 z m)) (ec60404_4710_1_9612 j D hj hd R hr z genericMarker m genericMarker_1 tiny ht ht')

private theorem ec60404_4710_1_9614 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec60404_4710_1_5649 j D R z m T) (ec60404_4710_1_5457 z m) → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec60404_4710_1_5865 j D R z m tiny) (ec60404_4710_1_5649 j D R z m T)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec60404_4710_1_5457 z m) (ec60404_4710_1_5457 z m)) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ @add_lt_add Real _ _ _ _ _ _ _ _ (ec60404_4710_1_9613 j D hj hd R hr z genericMarker m genericMarker_1 tiny ht ht')

private theorem ec60404_4710_1_9615 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec60404_4710_1_5865 j D R z m tiny) (ec60404_4710_1_5649 j D R z m T)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec60404_4710_1_5457 z m) (ec60404_4710_1_5457 z m)) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T tiny : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_9614 j D hj hd R hr z genericMarker m genericMarker_1 T tiny ht ht' (ec60404_4710_1_9404_q847 j D hj hd R hr z genericMarker m genericMarker_1 T hT hT')

private theorem ec60404_4710_1_9616 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → ec60404_4710_1_5980 j D R z m T tiny (ec60404_4710_1_5372 z m) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T tiny : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ @Eq.mpr (ec60404_4710_1_5980 j D R z m T tiny (ec60404_4710_1_5372 z m)) (ec60404_4710_1_5980 j D R z m T tiny (ec60404_4710_1_5759 z m)) (@id (@Eq Prop (ec60404_4710_1_5980 j D R z m T tiny (ec60404_4710_1_5372 z m)) (ec60404_4710_1_5980 j D R z m T tiny (ec60404_4710_1_5759 z m))) (@congrArg Real Prop (ec60404_4710_1_5372 z m) (ec60404_4710_1_5759 z m) (fun (_a : Real) ↦ ec60404_4710_1_5980 j D R z m T tiny _a) (@Eq.symm Real (ec60404_4710_1_5759 z m) (ec60404_4710_1_5372 z m) (@add_halves Real ec60404_4710_1_160 (@ZeroLEOneClass.neZero.two Real ec60404_4710_1_217 Real.partialOrder Real.instZeroLEOneClass (@NeZero.charZero_one Real ec60404_4710_1_217 (@FloorSemiring.instCharZero Real (@Ring.toSemiring Real Real.instRing) Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing))) ec60404_4710_1_146) (ec60404_4710_1_5372 z m))))) (ec60404_4710_1_9615 j D hj hd R hr z genericMarker m genericMarker_1 T tiny hT hT' ht ht')

private theorem ec60404_4710_1_9617_q847_oai :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → @LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec60404_4710_1_5372 z m) (ec60404_4710_1_5329 z m) → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec60404_4710_1_5975 j D R z m T tiny) (ec60404_4710_1_5329 z m) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T tiny : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ @lt_of_lt_of_le Real Real.instPreorder (ec60404_4710_1_5975 j D R z m T tiny) (ec60404_4710_1_5372 z m) (ec60404_4710_1_5329 z m) (ec60404_4710_1_9616 j D hj hd R hr z genericMarker m genericMarker_1 T tiny hT hT' ht ht')

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9617_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9617_q847_oai
