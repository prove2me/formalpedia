-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9404_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:36:21.683106+00:00
-- url     : https://prove2.me/submissions/5bdb552b-c476-4ae6-b111-d71a33f0be6a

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
import Theorems.hex_3c.hex_97.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_8848_q847
import Theorems.hex_49.hex_f9.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_8933_q847
import Theorems.hex_9a.hex_eb.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9023_q847
import Theorems.hex_b9.hex_57.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9142_q847
import Theorems.hex_84.hex_9a.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9225_q847
import Theorems.hex_14.hex_64.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9254_q847
import Theorems.hex_b3.hex_b9.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9260_q847
import Theorems.hex_4b.hex_e4.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9319_q847
import Theorems.hex_9d.hex_f4.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9323_q847
import Theorems.hex_2e.hex_49.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9362_q847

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

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -ₗ L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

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

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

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

end Scale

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

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h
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

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

theorem gapR (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    b = a + d * (y - x) := by rw [mul_sub, e, f]; ring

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

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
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
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

private theorem ec60404_4710_1_52 :
    ∀ (R y a b c : Real), @Eq Real (Real.exp R) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) y) c :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (Real.exp R)

private theorem ec60404_4710_1_54 :
    ∀ (R : Real), @Eq Real (Real.exp R) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (Real.exp R)

private theorem ec60404_4710_1_132 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_136 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_158 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec60404_4710_1_132 (nat_lit 0)

private theorem ec60404_4710_1_165 :
    ∀ (j : Nat), @Eq Real (ec60404_4710_1_133 j) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_169 :
    ∀ (j : Nat) (y a b c : Real), @Eq Real (ec60404_4710_1_133 j) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) c :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_178 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec60404_4710_1_51 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec60404_4710_1_51

private theorem ec60404_4710_1_182 :
    ∀ (D : Nat), @Eq Real (ec60404_4710_1_134 D) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_134 D)

private theorem ec60404_4710_1_207 :
    ∀ (j : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) c) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_223 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_158 (nat_lit 1)

private theorem ec60404_4710_1_228 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 5) y) :=
  ec60404_4710_1_158 (nat_lit 5)

private theorem ec60404_4710_1_234 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec60404_4710_1_158 (nat_lit 0)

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

private theorem ec60404_4710_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_266 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_177 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec60404_4710_1_177

private theorem ec60404_4710_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_276 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s ec60404_4710_1_148 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_281 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_284 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_177 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_177 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec60404_4710_1_177

private theorem ec60404_4710_1_302 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_177), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_177 s ec60404_4710_1_177 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec60404_4710_1_177

private theorem ec60404_4710_1_307 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_177) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_177 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_177 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec60404_4710_1_177 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_177 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec60404_4710_1_177

private theorem ec60404_4710_1_313 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_177 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_177 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec60404_4710_1_177

private theorem ec60404_4710_1_315 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_148 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_148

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

private theorem ec60404_4710_1_415 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s ec60404_4710_1_343 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_421 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_422 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_259 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_452 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec60404_4710_1_343 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_468 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_343 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_472 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_490 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_492 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_498 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_343 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_510 :
    ∀ (y : Real), @LT.lt Real Real.instLT ec60404_4710_1_365 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) y ec60404_4710_1_365) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.grew ec60404_4710_1_365

private theorem ec60404_4710_1_511 :
    ∀ (R b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_4710_1_232 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) ec60404_4710_1_232) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) c) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (Real.exp R) ec60404_4710_1_232

private theorem ec60404_4710_1_532 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE ec60404_4710_1_373 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec60404_4710_1_373

private theorem ec60404_4710_1_539 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 → @LE.le Real Real.instLE ec60404_4710_1_364 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364

private theorem ec60404_4710_1_556 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s ec60404_4710_1_474 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_561 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_584 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_474 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec60404_4710_1_474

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

private theorem ec60404_4710_1_663 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec60404_4710_1_474 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_668 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_675 :
    ∀ (j : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_4710_1_232 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) ec60404_4710_1_232) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) c) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_4710_1_133 j) ec60404_4710_1_232

private theorem ec60404_4710_1_691 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_360 R OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hr

private theorem ec60404_4710_1_697 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_715 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec60404_4710_1_136 (nat_lit 1) (nat_lit 0) ec60404_4710_1_232

private theorem ec60404_4710_1_773 :
    ∀ (j : Nat), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_133 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_365)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_4710_1_133 j) ec60404_4710_1_365

private theorem ec60404_4710_1_804 :
    ∀ (j n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec60404_4710_1_730 j)

private theorem ec60404_4710_1_824 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_4710_1_359 R) R Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec60404_4710_1_359 R Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_863 :
    ∀ (c : Real), @LE.le Real Real.instLE ec60404_4710_1_382 ec60404_4710_1_232 → @LE.le Real Real.instLE ec60404_4710_1_232 c → @LE.le Real Real.instLE ec60404_4710_1_382 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec60404_4710_1_382 ec60404_4710_1_232

private theorem ec60404_4710_1_866 :
    ∀ (R : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_800 R) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_4710_1_800 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_4710_1_800 R)

private theorem ec60404_4710_1_936 :
    ∀ (j : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_880 j)

private theorem ec60404_4710_1_1040 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_510 (ec60404_4710_1_133 j) (ec60404_4710_1_397 j hj).1

private theorem ec60404_4710_1_1046 :
    ∀ (D : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LT.lt Real Real.instLT (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LE.le Real Real.instLE (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LE.le Real Real.instLE (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LE.le Real Real.instLE (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)))))))))))))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)

private theorem ec60404_4710_1_1105 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_382) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_382 ec60404_4710_1_232 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_197)

private theorem ec60404_4710_1_1139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Inv.inv Real Real.instInv ec60404_4710_1_961) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 4) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec60404_4710_1_961 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

private theorem ec60404_4710_1_1216 :
    ∀ (D : Nat) (R : Real) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_4710_1_1160 D R)

private theorem ec60404_4710_1_1276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_980) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_980 ec60404_4710_1_232 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_1329 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_365 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec60404_4710_1_365 ec60404_4710_1_232 Bool.false (nat_lit 1) ec60404_4710_1_252)

private theorem ec60404_4710_1_1350 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  fun (R : Real) ↦ ec60404_4710_1_349 (ec60404_4710_1_1170 R)

private theorem ec60404_4710_1_1351 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  fun (R : Real) ↦ ec60404_4710_1_352 (ec60404_4710_1_1170 R)

private theorem ec60404_4710_1_1356 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) ec60404_4710_1_148 (ec60404_4710_1_1170 R) :=
  fun (R : Real) ↦ ec60404_4710_1_276 (ec60404_4710_1_1170 R)

private theorem ec60404_4710_1_1404 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_55 R) :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_539 (ec60404_4710_1_55 R) ec60404_4710_1_697 (ec60404_4710_1_400 R hr OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_1408 :
    ∀ (R : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec60404_4710_1_877 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) R)) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_877 R) R Bool.false (nat_lit 2) (nat_lit 0) (ec60404_4710_1_824 R)

private theorem ec60404_4710_1_1477 :
    @LE.le Real Real.instLE ec60404_4710_1_382 ec60404_4710_1_232 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec60404_4710_1_382 ec60404_4710_1_232 ec60404_4710_1_1105

private theorem ec60404_4710_1_1480 :
    @LE.le Real Real.instLE ec60404_4710_1_232 ec60404_4710_1_382 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_382 ec60404_4710_1_232 ec60404_4710_1_1105

private theorem ec60404_4710_1_1487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Inv.inv Real Real.instInv ec60404_4710_1_1325) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 2) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec60404_4710_1_1325 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_1548 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_148 ec60404_4710_1_1402 :=
  ec60404_4710_1_276 ec60404_4710_1_1402

private theorem ec60404_4710_1_1555 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  ec60404_4710_1_352 ec60404_4710_1_1402

private theorem ec60404_4710_1_1557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  ec60404_4710_1_349 ec60404_4710_1_1402

private theorem ec60404_4710_1_1601 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1602 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_168 ec60404_4710_1_1421 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1829 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1554 R) ec60404_4710_1_259 (ec60404_4710_1_1554 R) :=
  fun (R : Real) ↦ ec60404_4710_1_408 (ec60404_4710_1_1554 R)

private theorem ec60404_4710_1_1831 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1554 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1554 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (R : Real) ↦ ec60404_4710_1_472 (ec60404_4710_1_1554 R)

private theorem ec60404_4710_1_1832 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1554 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1554 R) d t :=
  fun (R : Real) ↦ ec60404_4710_1_421 (ec60404_4710_1_1554 R)

private theorem ec60404_4710_1_1837 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1554 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1554 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (R : Real) ↦ ec60404_4710_1_492 (ec60404_4710_1_1554 R)

private theorem ec60404_4710_1_1843 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec60404_4710_1_877 R) R Bool.false (nat_lit 2) (nat_lit 1) (ec60404_4710_1_824 R) (@Eq.refl Bool Bool.true)).1 (ec60404_4710_1_691 R hr)

private theorem ec60404_4710_1_1854 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1799 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1799 R)

private theorem ec60404_4710_1_1856 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1799 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1799 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1799 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1799 R)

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

private theorem ec60404_4710_1_1962 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (D : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_1966 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1968 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1971 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_259 (ec60404_4710_1_1737 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_1972 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1988 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_259 (ec60404_4710_1_1735 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1989 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (D : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_2007 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) d t :=
  fun (D : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_2012 :
    ∀ (D k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1987 D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1987 D) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1987 D) (Nat.add k l) (Bool.or s t) :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1987 D)

private theorem ec60404_4710_1_2013 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2014 :
    ∀ (D : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1987 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1987 D)

private theorem ec60404_4710_1_2015 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1980 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2273 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_668 (ec60404_4710_1_2061 j)

private theorem ec60404_4710_1_2289 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j) ec60404_4710_1_466 (ec60404_4710_1_2061 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_611 (ec60404_4710_1_2061 j)

private theorem ec60404_4710_1_2296 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_613 (ec60404_4710_1_2061 j)

private theorem ec60404_4710_1_2297 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_466 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_602 (ec60404_4710_1_2061 j)

private theorem ec60404_4710_1_2309 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2271 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2271 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2271 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_2271 j)

private theorem ec60404_4710_1_2342 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_561 (ec60404_4710_1_2110 j)

private theorem ec60404_4710_1_2343 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_474 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_598 (ec60404_4710_1_2110 j)

private theorem ec60404_4710_1_2344 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_474 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_584 (ec60404_4710_1_2110 j)

private theorem ec60404_4710_1_2347 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j) ec60404_4710_1_474 (ec60404_4710_1_2110 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_556 (ec60404_4710_1_2110 j)

private theorem ec60404_4710_1_2373 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2341 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2341 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2341 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_2341 j)

private theorem ec60404_4710_1_2419 :
    ∀ (j : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2271 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2271 j) y l → @LE.le Real Real.instLE ec60404_4710_1_232 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2271 j) (Nat.add k l) Bool.false :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_2271 j) ec60404_4710_1_232

private theorem ec60404_4710_1_2424 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2261 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2261 D R) d t :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_421 (ec60404_4710_1_2261 D R)

private theorem ec60404_4710_1_2427 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2261 D R) ec60404_4710_1_259 (ec60404_4710_1_2261 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_408 (ec60404_4710_1_2261 D R)

private theorem ec60404_4710_1_2431 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2261 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2261 D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_472 (ec60404_4710_1_2261 D R)

private theorem ec60404_4710_1_2434 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2261 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2261 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_492 (ec60404_4710_1_2261 D R)

private theorem ec60404_4710_1_2466 :
    ∀ (D : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2452 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_2452 D R)

private theorem ec60404_4710_1_2467 :
    ∀ (D : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2452 D R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2452 D R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2452 D R) (Nat.add k l) (Bool.or s t) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_2452 D R)

private theorem ec60404_4710_1_2666 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) ec60404_4710_1_79 (ec60404_4710_1_250 R) :=
  fun (R : Real) ↦ ec60404_4710_1_336 (ec60404_4710_1_1170 R) ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)

private theorem ec60404_4710_1_2989 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_648 :=
  ec60404_4710_1_336 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548

private theorem ec60404_4710_1_3096 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_631 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617

private theorem ec60404_4710_1_3192 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_3187 j D R) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3205 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_3187 j D R) → @LE.le Real Real.instLE y (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3207 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_3187 j D R) → @LE.le Real Real.instLE x (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3211 :
    ∀ (j D : Nat) (R x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_3187 j D R) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_3187 j D R)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_3187 j D R)) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_3187 j D R) (nat_lit 1048576)

private theorem ec60404_4710_1_3212 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3219 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_3187 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3220 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3327 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1554 R) ec60404_4710_1_148 (ec60404_4710_1_898 R) :=
  fun (R : Real) ↦ ec60404_4710_1_1832 R ec60404_4710_1_148 (ec60404_4710_1_939 R) (ec60404_4710_1_898 R) (ec60404_4710_1_1829 R)

private theorem ec60404_4710_1_3411 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_148 (ec60404_4710_1_1250 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)

private theorem ec60404_4710_1_3442 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3368 j D R) ec60404_4710_1_175 (ec60404_4710_1_3368 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_323 (ec60404_4710_1_3368 j D R)

private theorem ec60404_4710_1_3446 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3368 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3368 j D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_274 (ec60404_4710_1_3368 j D R)

private theorem ec60404_4710_1_3447 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3368 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3368 j D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_281 (ec60404_4710_1_3368 j D R)

private theorem ec60404_4710_1_3514 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_148 (ec60404_4710_1_1459 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_2007 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)

private theorem ec60404_4710_1_3516 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_148 (ec60404_4710_1_1043 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)

private theorem ec60404_4710_1_3650 :
    ∀ (j : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2271 j) ec60404_4710_1_1164 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2271 j) ec60404_4710_1_2383 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2271 j) (Nat.add ec60404_4710_1_1164 ec60404_4710_1_2383) (Bool.or s t) :=
  fun (j : Nat) ↦ ec60404_4710_1_2309 j ec60404_4710_1_1164 ec60404_4710_1_2383

private theorem ec60404_4710_1_3810 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j) ec60404_4710_1_350 (ec60404_4710_1_1583 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_2273 j ec60404_4710_1_350 ec60404_4710_1_382 (ec60404_4710_1_1583 j) (ec60404_4710_1_2289 j)

private theorem ec60404_4710_1_3848 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1554 R) ec60404_4710_1_79 (ec60404_4710_1_390 R) :=
  fun (R : Real) ↦ ec60404_4710_1_1832 R ec60404_4710_1_79 ec60404_4710_1_130 (ec60404_4710_1_390 R) (ec60404_4710_1_3327 R)

private theorem ec60404_4710_1_3852 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j) ec60404_4710_1_343 (ec60404_4710_1_1398 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_2342 j ec60404_4710_1_343 (ec60404_4710_1_988 j) (ec60404_4710_1_1398 j) (ec60404_4710_1_2347 j)

private theorem ec60404_4710_1_3923 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2261 D R) ec60404_4710_1_148 (ec60404_4710_1_1648 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2424 D R ec60404_4710_1_148 (ec60404_4710_1_939 R) (ec60404_4710_1_1648 D R) (ec60404_4710_1_2427 D R)

private theorem ec60404_4710_1_3946 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_79 (ec60404_4710_1_1013 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)

private theorem ec60404_4710_1_3959 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_79 ec60404_4710_1_776 :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)

private theorem ec60404_4710_1_4004 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_79 (ec60404_4710_1_1103 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_2007 D ec60404_4710_1_79 ec60404_4710_1_365 (ec60404_4710_1_1103 D) (ec60404_4710_1_3514 D)

private theorem ec60404_4710_1_4233 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j) ec60404_4710_1_177 (ec60404_4710_1_1308 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_2273 j ec60404_4710_1_177 (ec60404_4710_1_133 j) (ec60404_4710_1_1308 j) (ec60404_4710_1_3810 j)

private theorem ec60404_4710_1_4236 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j)) (ec60404_4710_1_133 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_466 ec60404_4710_1_177) :=
  fun (j : Nat) ↦ ec60404_4710_1_2297 j ec60404_4710_1_177 (ec60404_4710_1_133 j) (ec60404_4710_1_1308 j) (ec60404_4710_1_3810 j)

private theorem ec60404_4710_1_4254 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j) ec60404_4710_1_219 ec60404_4710_1_1094 :=
  fun (j : Nat) ↦ ec60404_4710_1_2342 j ec60404_4710_1_219 (ec60404_4710_1_133 j) ec60404_4710_1_1094 (ec60404_4710_1_3852 j)

private theorem ec60404_4710_1_4329 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2261 D R) ec60404_4710_1_79 (ec60404_4710_1_1358 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2424 D R ec60404_4710_1_79 (ec60404_4710_1_244 D) (ec60404_4710_1_1358 D R) (ec60404_4710_1_3923 D R)

private theorem ec60404_4710_1_4385 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_1646 R) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3207 j D R (ec60404_4710_1_1646 R) (ec60404_4710_1_2538 j D R) (ec60404_4710_1_3192 j D R)

private theorem ec60404_4710_1_4387 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2538 j D R) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3205 j D R (ec60404_4710_1_1646 R) (ec60404_4710_1_2538 j D R) (ec60404_4710_1_3192 j D R)

private theorem ec60404_4710_1_4412 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_2110 j) ec60404_4710_1_84 ec60404_4710_1_640 :=
  fun (j : Nat) ↦ ec60404_4710_1_2342 j ec60404_4710_1_84 ec60404_4710_1_365 ec60404_4710_1_640 (ec60404_4710_1_4254 j)

private theorem ec60404_4710_1_4415 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j) ec60404_4710_1_89 ec60404_4710_1_609 :=
  fun (j : Nat) ↦ ec60404_4710_1_2273 j ec60404_4710_1_89 (ec60404_4710_1_880 j) ec60404_4710_1_609 (ec60404_4710_1_4233 j)

private theorem ec60404_4710_1_4416 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466 ec60404_4710_1_89) :=
  fun (j : Nat) ↦ ec60404_4710_1_2296 j ec60404_4710_1_89 (ec60404_4710_1_880 j) ec60404_4710_1_609 (ec60404_4710_1_4233 j)

private theorem ec60404_4710_1_4470 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3368 j D R) ec60404_4710_1_100 ec60404_4710_1_587 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_263 (ec60404_4710_1_3368 j D R) ec60404_4710_1_100 (ec60404_4710_1_3187 j D R) ec60404_4710_1_587 (ec60404_4710_1_3442 j D R)

private theorem ec60404_4710_1_4509 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466 (nat_lit 1)) :=
  fun (j : Nat) ↦ ec60404_4710_1_2296 j (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec60404_4710_1_4415 j)

private theorem ec60404_4710_1_4560 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2271 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_4710_1_232) (Nat.mul (nat_lit 2) ec60404_4710_1_549) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_2271 j) ec60404_4710_1_232 ec60404_4710_1_549 (nat_lit 2) (ec60404_4710_1_2297 j (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec60404_4710_1_4415 j))

private theorem ec60404_4710_1_4570 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_1906 j D R) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3205 j D R (ec60404_4710_1_1223 D R) (ec60404_4710_1_1906 j D R) (ec60404_4710_1_4387 j D R)

private theorem ec60404_4710_1_4685 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1290 D R)) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ (ec60404_4710_1_3211 j D R (ec60404_4710_1_1290 D R) (ec60404_4710_1_3207 j D R (ec60404_4710_1_1309 D R) (ec60404_4710_1_992 j) (ec60404_4710_1_4570 j D R))).1

private theorem ec60404_4710_1_4710 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 :=
  ec60404_4710_1_315 ec60404_4710_1_1402 ec60404_4710_1_1302 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1551) (ec60404_4710_1_1555 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1551 ec60404_4710_1_713 ec60404_4710_1_957 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1551 ec60404_4710_1_450 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1551 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1551) (ec60404_4710_1_1557 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec60404_4710_1_1551 ec60404_4710_1_403 ec60404_4710_1_980 ec60404_4710_1_482 ec60404_4710_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1551 ec60404_4710_1_232 ec60404_4710_1_329 (nat_lit 2) (ec60404_4710_1_1555 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989)) (ec60404_4710_1_1557 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) ec60404_4710_1_1276))

private theorem ec60404_4710_1_4718 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (Nat.add ec60404_4710_1_696 ec60404_4710_1_1016) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 (nat_lit 0) (ec60404_4710_1_249 ec60404_4710_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1599) (ec60404_4710_1_1601 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1599 ec60404_4710_1_696 ec60404_4710_1_1016 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1599 ec60404_4710_1_462 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_4710_1_1599 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1599) (ec60404_4710_1_1602 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1599 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_506 ec60404_4710_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1599 ec60404_4710_1_232 ec60404_4710_1_280 (nat_lit 69) (ec60404_4710_1_1601 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1599 ec60404_4710_1_1001 ec60404_4710_1_457 (nat_lit 100) (ec60404_4710_1_1602 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec60404_4710_1_4731 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_130 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 ec60404_4710_1_130 ec60404_4710_1_4718 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_130 ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec60404_4710_1_4782 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2271 j) (Nat.add ec60404_4710_1_1245 ec60404_4710_1_1711) (Bool.or Bool.false Bool.false) :=
  fun (j : Nat) ↦ ec60404_4710_1_2309 j ec60404_4710_1_1245 ec60404_4710_1_1711 Bool.false Bool.false (ec60404_4710_1_2419 j ec60404_4710_1_382 ec60404_4710_1_661 ec60404_4710_1_887 (ec60404_4710_1_4509 j) (ec60404_4710_1_2297 j ec60404_4710_1_350 ec60404_4710_1_382 (ec60404_4710_1_1583 j) (ec60404_4710_1_2289 j)) ec60404_4710_1_1480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_2271 j) (ec60404_4710_1_723 j) (ec60404_4710_1_880 j) ec60404_4710_1_1319 ec60404_4710_1_732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_2271 j) (ec60404_4710_1_133 j) ec60404_4710_1_382 ec60404_4710_1_819 ec60404_4710_1_916 (ec60404_4710_1_2296 j ec60404_4710_1_177 (ec60404_4710_1_133 j) (ec60404_4710_1_1308 j) (ec60404_4710_1_3810 j)) (ec60404_4710_1_2296 j ec60404_4710_1_350 ec60404_4710_1_382 (ec60404_4710_1_1583 j) (ec60404_4710_1_2289 j))) (ec60404_4710_1_2297 j ec60404_4710_1_89 (ec60404_4710_1_880 j) ec60404_4710_1_609 (ec60404_4710_1_4233 j)) (ec60404_4710_1_353 j))

private theorem ec60404_4710_1_4785 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1735 j) (ec60404_4710_1_712 ec60404_4710_1_1814) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1980 j)) (ec60404_4710_1_1972 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2013 j ec60404_4710_1_566 ec60404_4710_1_1814 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j)) ec60404_4710_1_1329) (ec60404_4710_1_2013 j ec60404_4710_1_855 ec60404_4710_1_1381 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_988 j) (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (ec60404_4710_1_1040 j hj)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_1980 j) (ec60404_4710_1_988 j) (ec60404_4710_1_807 j) ec60404_4710_1_718 ec60404_4710_1_1006 (ec60404_4710_1_1972 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_1980 j) (ec60404_4710_1_133 j) ec60404_4710_1_501 ec60404_4710_1_551 ec60404_4710_1_500 (ec60404_4710_1_1968 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (ec60404_4710_1_1972 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j))) (ec60404_4710_1_773 j))))

private theorem ec60404_4710_1_4787 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_134 D) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) ↦ ec60404_4710_1_422 (ec60404_4710_1_1737 D) (ec60404_4710_1_806 ec60404_4710_1_1730) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_134 D) (nat_lit 0) ec60404_4710_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1987 D)) (ec60404_4710_1_1962 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2012 D ec60404_4710_1_734 ec60404_4710_1_1730 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1987 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_2014 D) (ec60404_4710_1_1989 D ec60404_4710_1_79 ec60404_4710_1_365 (ec60404_4710_1_1103 D) (ec60404_4710_1_3514 D)) ec60404_4710_1_1329) (ec60404_4710_1_2012 D ec60404_4710_1_566 ec60404_4710_1_1370 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1987 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_968 D) (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2014 D) (ec60404_4710_1_1989 D (nat_lit 1) (ec60404_4710_1_968 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4004 D)) (ec60404_4710_1_510 (ec60404_4710_1_134 D) (ec60404_4710_1_239 D hd).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_1987 D) (ec60404_4710_1_968 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_134 D) ec60404_4710_1_501) ec60404_4710_1_500 ec60404_4710_1_1143 (ec60404_4710_1_1962 D (nat_lit 1) (ec60404_4710_1_968 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4004 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_1987 D) (ec60404_4710_1_134 D) ec60404_4710_1_501 ec60404_4710_1_772 ec60404_4710_1_619 (ec60404_4710_1_1989 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)) (ec60404_4710_1_1962 D ec60404_4710_1_79 ec60404_4710_1_365 (ec60404_4710_1_1103 D) (ec60404_4710_1_3514 D))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_4710_1_134 D) ec60404_4710_1_365))))

private theorem ec60404_4710_1_4788 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast D) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules D).2 (ec60404_4710_1_4787 D hd)

private theorem ec60404_4710_1_4790 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_244 D) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) ↦ ec60404_4710_1_539 (ec60404_4710_1_244 D) ec60404_4710_1_697 (ec60404_4710_1_400 (ec60404_4710_1_134 D) (ec60404_4710_1_4788 D hd) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_4798 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LE.le Real Real.instLE R (ec60404_4710_1_714 D R) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe R ec60404_4710_1_232 (ec60404_4710_1_134 D) R (ec60404_4710_1_714 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_800 R) R (ec60404_4710_1_800 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge R ec60404_4710_1_232 (ec60404_4710_1_800 R) ec60404_4710_1_232 (ec60404_4710_1_800 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single R) ec60404_4710_1_332 (ec60404_4710_1_866 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_405 R (ec60404_4710_1_134 D)) (ec60404_4710_1_714 D R) (ec60404_4710_1_1132 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge R (ec60404_4710_1_134 D) (ec60404_4710_1_800 R) (ec60404_4710_1_894 D) (ec60404_4710_1_1132 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single R) (ec60404_4710_1_182 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_4710_1_134 D) (ec60404_4710_1_800 R) ec60404_4710_1_232 (ec60404_4710_1_800 R) (ec60404_4710_1_866 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_134 D) R (ec60404_4710_1_894 D) (ec60404_4710_1_800 R) (ec60404_4710_1_1132 D R) (ec60404_4710_1_182 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_4710_1_134 D) ec60404_4710_1_232 (ec60404_4710_1_800 R) (ec60404_4710_1_800 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_4710_1_800 R))))) (ec60404_4710_1_691 R hr) (ec60404_4710_1_4788 D hd)

private theorem ec60404_4710_1_4805 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (ec60404_4710_1_1046 D R).1 (ec60404_4710_1_4787 D hd) (ec60404_4710_1_315 (ec60404_4710_1_1170 R) ec60404_4710_1_1302 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_877 R) (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1357 R)) (ec60404_4710_1_1351 R ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1357 R) ec60404_4710_1_713 ec60404_4710_1_957 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_1357 R) ec60404_4710_1_450 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1357 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1357 R)) (ec60404_4710_1_1350 R (nat_lit 1) R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_2666 R)) (ec60404_4710_1_691 R hr))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1357 R) (ec60404_4710_1_3 R) (ec60404_4710_1_877 R) ec60404_4710_1_482 ec60404_4710_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_1357 R) R ec60404_4710_1_329 (nat_lit 2) (ec60404_4710_1_1351 R (nat_lit 1) R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_2666 R))) (ec60404_4710_1_1350 R ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)) (ec60404_4710_1_1408 R))))

private theorem ec60404_4710_1_4806 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R))) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (ec60404_4710_1_1046 D R).2.2.2.2.2.2.2.2.2.2.1 (ec60404_4710_1_4805 D hd R hr)

private theorem ec60404_4710_1_4818 :
    ∀ (j D : Nat) (R : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_328 (ec60404_4710_1_3368 j D R) ec60404_4710_1_1297 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_3187 j D R) (nat_lit 0) ec60404_4710_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_3445 j D R)) (ec60404_4710_1_3447 j D R ec60404_4710_1_100 (ec60404_4710_1_3187 j D R) ec60404_4710_1_587 (ec60404_4710_1_3442 j D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_3445 j D R) ec60404_4710_1_703 ec60404_4710_1_969 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_3445 j D R) ec60404_4710_1_410 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_3445 j D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_3445 j D R)) (ec60404_4710_1_3446 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_4470 j D R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_3445 j D R) ec60404_4710_1_379 (ec60404_4710_1_3187 j D R) ec60404_4710_1_416 ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_3445 j D R) ec60404_4710_1_232 ec60404_4710_1_271 (nat_lit 1048576) (ec60404_4710_1_3447 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_4470 j D R))) (ec60404_4710_1_3446 j D R ec60404_4710_1_100 (ec60404_4710_1_3187 j D R) ec60404_4710_1_587 (ec60404_4710_1_3442 j D R)) (ec60404_4710_1_3211 j D R ec60404_4710_1_232 (ec60404_4710_1_3207 j D R ec60404_4710_1_378 (ec60404_4710_1_1412 R) (ec60404_4710_1_4385 j D R))).1))

private theorem ec60404_4710_1_4819 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_3187 j D R) (ec60404_4710_1_4818 j D R)

private theorem ec60404_4710_1_4820 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1678 j) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1916 j)) (ec60404_4710_1_1903 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_1932 j ec60404_4710_1_734 ec60404_4710_1_1819 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_4785 j hj)) (ec60404_4710_1_1932 j ec60404_4710_1_855 ec60404_4710_1_1363 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 ec60404_4710_1_1954)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1916 j) (ec60404_4710_1_723 j) (ec60404_4710_1_880 j) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1916 j) (ec60404_4710_1_133 j) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_1903 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_1903 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j))) (ec60404_4710_1_1915 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (ec60404_4710_1_353 j))))

private theorem ec60404_4710_1_4832 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2452 D R) (Nat.add ec60404_4710_1_734 ec60404_4710_1_1819) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_2467 D R ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_2452 D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_244 D) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_2466 D R) (ec60404_4710_1_2431 D R ec60404_4710_1_79 (ec60404_4710_1_244 D) (ec60404_4710_1_1358 D R) (ec60404_4710_1_3923 D R)) (ec60404_4710_1_4790 D hd)) (ec60404_4710_1_2467 D R ec60404_4710_1_855 ec60404_4710_1_1363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_2452 D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_939 R) (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_2466 D R) (ec60404_4710_1_2431 D R ec60404_4710_1_148 (ec60404_4710_1_939 R) (ec60404_4710_1_1648 D R) (ec60404_4710_1_2427 D R)) (ec60404_4710_1_422 (ec60404_4710_1_1554 R) ec60404_4710_1_2090 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_939 R) (nat_lit 0) ec60404_4710_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1799 R)) (ec60404_4710_1_1837 R ec60404_4710_1_148 (ec60404_4710_1_939 R) (ec60404_4710_1_898 R) (ec60404_4710_1_1829 R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_1856 R ec60404_4710_1_566 ec60404_4710_1_1777 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1799 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_55 R) (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_1854 R) (ec60404_4710_1_1831 R (nat_lit 1) (ec60404_4710_1_55 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3848 R)) (ec60404_4710_1_1404 R hr)) (ec60404_4710_1_1856 R ec60404_4710_1_734 ec60404_4710_1_1390 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1799 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_130 (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_1854 R) (ec60404_4710_1_1831 R ec60404_4710_1_79 ec60404_4710_1_130 (ec60404_4710_1_390 R) (ec60404_4710_1_3327 R)) ec60404_4710_1_4731) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1799 R) (ec60404_4710_1_376 R) (ec60404_4710_1_939 R) ec60404_4710_1_1033 ec60404_4710_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1799 R) (ec60404_4710_1_55 R) ec60404_4710_1_130 ec60404_4710_1_500 ec60404_4710_1_619 (ec60404_4710_1_1837 R (nat_lit 1) (ec60404_4710_1_55 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3848 R)) (ec60404_4710_1_1837 R ec60404_4710_1_79 ec60404_4710_1_130 (ec60404_4710_1_390 R) (ec60404_4710_1_3327 R))) (ec60404_4710_1_1831 R ec60404_4710_1_148 (ec60404_4710_1_939 R) (ec60404_4710_1_898 R) (ec60404_4710_1_1829 R)) (ec60404_4710_1_1843 R hr)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_2452 D R) (ec60404_4710_1_1107 D R) (ec60404_4710_1_1241 D R) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_2452 D R) (ec60404_4710_1_244 D) (ec60404_4710_1_939 R) ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_2434 D R ec60404_4710_1_79 (ec60404_4710_1_244 D) (ec60404_4710_1_1358 D R) (ec60404_4710_1_3923 D R)) (ec60404_4710_1_2434 D R ec60404_4710_1_148 (ec60404_4710_1_939 R) (ec60404_4710_1_1648 D R) (ec60404_4710_1_2427 D R))) (ec60404_4710_1_2431 D R (nat_lit 1) (ec60404_4710_1_1241 D R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4329 D R)) (ec60404_4710_1_4806 D hd R hr)))

private theorem ec60404_4710_1_4836 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_1241 D R) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_422 (ec60404_4710_1_2261 D R) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_1241 D R) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_2452 D R)) (ec60404_4710_1_2434 D R (nat_lit 1) (ec60404_4710_1_1241 D R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4329 D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_4832 D hd R hr)

private theorem ec60404_4710_1_4870 :
    ∀ (D : Nat) (R : Real) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1216 D R

private theorem ec60404_4710_1_4871 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4820 j hj

private theorem ec60404_4710_1_4895 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_3293 j D R) (ec60404_4710_1_3348 j D R)) ec60404_4710_1_152)) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_4897 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_3187 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3219 j D R

private theorem ec60404_4710_1_4902 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3220 j D R

private theorem ec60404_4710_1_4907 :
    ∀ (z : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (@LE.le Real Real.instLE (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec60404_4710_1_111 z)

private theorem ec60404_4710_1_4911 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1290 D R)) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4685 j D R

private theorem ec60404_4710_1_4914 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4819 j D R

private theorem ec60404_4710_1_4920 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3212 j D R

private theorem ec60404_4710_1_4934 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (@LE.le Real Real.instLE (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4907 z).2

private theorem ec60404_4710_1_4935 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4907 z).1

private theorem ec60404_4710_1_4937 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LE.le Real Real.instLE R (ec60404_4710_1_714 D R) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_4798 D hd R hr

private theorem ec60404_4710_1_4957 :
    ∀ (z : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z)

private theorem ec60404_4710_1_4959 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4928 z) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_4928 z)).2.1

private theorem ec60404_4710_1_4966 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_111 z)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules z).1

private theorem ec60404_4710_1_4986 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (ec60404_4710_1_4967 j D R z) (ec60404_4710_1_4967 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_4967 j D R z)

private theorem ec60404_4710_1_4993 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_4967 j D R z) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_4967 j D R z)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_4967 j D R z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_4967 j D R z) (nat_lit 1048576)

private theorem ec60404_4710_1_4995 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4967 j D R z) → @LT.lt Real Real.instLT (ec60404_4710_1_4967 j D R z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4967 j D R z)

private theorem ec60404_4710_1_4996 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_4967 j D R z)

private theorem ec60404_4710_1_4999 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4967 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_4967 j D R z)

private theorem ec60404_4710_1_5036 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5031 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5031 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_281 (ec60404_4710_1_5031 j D R z)

private theorem ec60404_4710_1_5037 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5031 j D R z) ec60404_4710_1_175 (ec60404_4710_1_5031 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_323 (ec60404_4710_1_5031 j D R z)

private theorem ec60404_4710_1_5043 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5031 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5031 j D R z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_274 (ec60404_4710_1_5031 j D R z)

private theorem ec60404_4710_1_5090 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ec60404_4710_1_3243 j D R (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ @id (ec60404_4710_1_3243 j D R (ec60404_4710_1_111 z)) (@ec60404_4710_1_178 (ec60404_4710_1_3293 j D R) (ec60404_4710_1_3348 j D R) z (ec60404_4710_1_4895 j D R z genericMarker).2.1)

private theorem ec60404_4710_1_5107 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4920 j D R (nat_lit 2) (ec60404_4710_1_111 z) (ec60404_4710_1_5090 j D R z genericMarker)

private theorem ec60404_4710_1_5109 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4902 j D R (nat_lit 3) (ec60404_4710_1_111 z) (ec60404_4710_1_5090 j D R z genericMarker)

private theorem ec60404_4710_1_5123 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_111 z)) (ec60404_4710_1_4967 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ (ec60404_4710_1_4993 j D R z (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_4967 j D R z) (ec60404_4710_1_4930 j D R) (ec60404_4710_1_4932 z) (ec60404_4710_1_4986 j D R z))).1

private theorem ec60404_4710_1_5124 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ (ec60404_4710_1_4934 z).1 (ec60404_4710_1_4897 j D R (ec60404_4710_1_111 z) (ec60404_4710_1_4914 j D R) (ec60404_4710_1_5109 j D R z genericMarker))

private theorem ec60404_4710_1_5127 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5031 j D R z) ec60404_4710_1_100 (ec60404_4710_1_5006 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_263 (ec60404_4710_1_5031 j D R z) ec60404_4710_1_100 (ec60404_4710_1_4913 j D R) (ec60404_4710_1_5006 j D R z) (ec60404_4710_1_5037 j D R z)

private theorem ec60404_4710_1_5140 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4959 z (ec60404_4710_1_4957 z (ec60404_4710_1_4897 j D R (ec60404_4710_1_4928 z) (ec60404_4710_1_4914 j D R) (ec60404_4710_1_4902 j D R (nat_lit 2) (ec60404_4710_1_4928 z) (ec60404_4710_1_5107 j D R z genericMarker))))

private theorem ec60404_4710_1_5166 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4967 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4967 j D R z) (ec60404_4710_1_328 (ec60404_4710_1_5031 j D R z) ec60404_4710_1_1355 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4967 j D R z) (nat_lit 0) ec60404_4710_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5044 j D R z)) (ec60404_4710_1_5036 j D R z (nat_lit 1) (ec60404_4710_1_4967 j D R z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5127 j D R z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5044 j D R z) ec60404_4710_1_801 ec60404_4710_1_974 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5044 j D R z) ec60404_4710_1_670 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5044 j D R z) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4913 j D R) (nat_lit 0) ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5044 j D R z)) (ec60404_4710_1_5043 j D R z ec60404_4710_1_100 (ec60404_4710_1_4913 j D R) (ec60404_4710_1_5006 j D R z) (ec60404_4710_1_5037 j D R z)) (ec60404_4710_1_4818 j D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5044 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4913 j D R)) (ec60404_4710_1_4967 j D R z) ec60404_4710_1_557 ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5044 j D R z) (ec60404_4710_1_4913 j D R) ec60404_4710_1_439 (nat_lit 1048576) (ec60404_4710_1_5036 j D R z ec60404_4710_1_100 (ec60404_4710_1_4913 j D R) (ec60404_4710_1_5006 j D R z) (ec60404_4710_1_5037 j D R z))) (ec60404_4710_1_5043 j D R z (nat_lit 1) (ec60404_4710_1_4967 j D R z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5127 j D R z)) (ec60404_4710_1_4993 j D R z (ec60404_4710_1_4913 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_4967 j D R z) (ec60404_4710_1_4930 j D R) (ec60404_4710_1_4932 z) (ec60404_4710_1_4986 j D R z))).1)))

private theorem ec60404_4710_1_5180 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5191 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4871 j hj

private theorem ec60404_4710_1_5218 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5180 m).1

private theorem ec60404_4710_1_5219 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (ec60404_4710_1_923 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5220 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1290 D R)) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4911 j D R

private theorem ec60404_4710_1_5227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z)) ec60404_4710_1_152)) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_5233 :
    ∀ (m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_111 m)

private theorem ec60404_4710_1_5234 :
    ∀ (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero T :=
  fun (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) ↦ ec60404_4710_1_360 T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hT

private theorem ec60404_4710_1_5236 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec60404_4710_1_923 m) ec60404_4710_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) (@Nat.cast Real Real.instNatCast ec60404_4710_1_197)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec60404_4710_1_923 m) ec60404_4710_1_197

private theorem ec60404_4710_1_5244 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 m) :=
  fun (m : Nat) ↦ (ec60404_4710_1_532 m).2.1 ec60404_4710_1_4710

private theorem ec60404_4710_1_5254 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4967 j D R z) → @LT.lt Real Real.instLT (ec60404_4710_1_4967 j D R z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_4995 j D R z

private theorem ec60404_4710_1_5260 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4967 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5166 j D R z

private theorem ec60404_4710_1_5263 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LE.le Real Real.instLE R (ec60404_4710_1_714 D R) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_4937 D hd R hr

private theorem ec60404_4710_1_5266 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_4996 j D R z

private theorem ec60404_4710_1_5280 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_111 z)) (ec60404_4710_1_4967 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5123 j D R z

private theorem ec60404_4710_1_5291 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4967 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_4999 j D R z

private theorem ec60404_4710_1_5301 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m (ec60404_4710_1_995 m)

private theorem ec60404_4710_1_5303 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5109 j D R z genericMarker

private theorem ec60404_4710_1_5307 :
    ∀ (j m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) (ec60404_4710_1_5235 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_804 j (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5317 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5124 j D R z genericMarker

private theorem ec60404_4710_1_5319 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5140 j D R z genericMarker

private theorem ec60404_4710_1_5336 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m)

private theorem ec60404_4710_1_5340 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4861 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (ec60404_4710_1_4861 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4861 z) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_4861 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4861 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_4861 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4861 z) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_4861 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4861 z) → @LE.le Real Real.instLE (ec60404_4710_1_4861 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4861 z)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4861 z)))))))))))))) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5233 m (ec60404_4710_1_4861 z)

private theorem ec60404_4710_1_5341 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5301 m).1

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

private theorem ec60404_4710_1_5388 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_4710_1_5344 m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5344 m))) (ec60404_4710_1_5344 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_4710_1_5344 m)

private theorem ec60404_4710_1_5398 :
    ∀ (z m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4861 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_4861 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4861 z) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_4861 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4861 z) → @LE.le Real Real.instLE (ec60404_4710_1_4861 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4861 z)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4861 z)))))))))) :=
  fun (z m : Nat) ↦ (ec60404_4710_1_5340 z m).2.2.2.2

private theorem ec60404_4710_1_5400 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m)

private theorem ec60404_4710_1_5404 :
    ∀ (m : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5360 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5360 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  fun (m : Nat) ↦ ec60404_4710_1_256 (ec60404_4710_1_5360 m)

private theorem ec60404_4710_1_5407 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_4710_1_5344 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5388 m).1

private theorem ec60404_4710_1_5409 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m)

private theorem ec60404_4710_1_5414 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5284 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5213 m))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_5284 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec60404_4710_1_5213 m)) :=
  fun (m : Nat) ↦ ec60404_4710_1_223 (ec60404_4710_1_5284 m) (ec60404_4710_1_5213 m)

private theorem ec60404_4710_1_5421 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5321 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5321 m)).2.1

private theorem ec60404_4710_1_5432 :
    ∀ (j m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_5358 j m)

private theorem ec60404_4710_1_5436 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_4870 D R (ec60404_4710_1_5296 j m)).2

private theorem ec60404_4710_1_5466 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ (ec60404_4710_1_5356 j m).1 (ec60404_4710_1_5191 j hj)

private theorem ec60404_4710_1_5468 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5290 m) ec60404_4710_1_1045) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_4710_1_5290 m) ec60404_4710_1_1045 Bool.false (nat_lit 1) (nat_lit 4) ec60404_4710_1_1139

private theorem ec60404_4710_1_5490 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m))) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5301 m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5499 :
    ∀ (m : Nat) (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5446 m) → @LE.le Real Real.instLE (ec60404_4710_1_5446 m) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5446 m)

private theorem ec60404_4710_1_5500 :
    ∀ (m : Nat) (y : Real), @LE.le Real Real.instLE (ec60404_4710_1_5446 m) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5446 m) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5446 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec60404_4710_1_5446 m)

private theorem ec60404_4710_1_5505 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LE.le Real Real.instLE (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R)))))))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5432 j m (ec60404_4710_1_5175 D R)

private theorem ec60404_4710_1_5509 :
    ∀ (j m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j m : Nat) ↦ (ec60404_4710_1_5356 j m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5510 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5505 j D R m).1

private theorem ec60404_4710_1_5538 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (ec60404_4710_1_5290 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5290 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5328 m) (ec60404_4710_1_5290 m)

private theorem ec60404_4710_1_5539 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5412 j D R m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp R) → @LT.lt Real Real.instLT (ec60404_4710_1_5412 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (Real.exp R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5412 j D R m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (Real.exp R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5412 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5412 j D R m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp R) → @LE.le Real Real.instLE (ec60404_4710_1_5412 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (Real.exp R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5412 j D R m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (Real.exp R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5412 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp R) → @LE.le Real Real.instLE (Real.exp R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5412 j D R m) → @LE.le Real Real.instLE (ec60404_4710_1_5412 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5412 j D R m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5412 j D R m)))))))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (Real.exp R) (ec60404_4710_1_5412 j D R m)

private theorem ec60404_4710_1_5548 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5390 m) ec60404_4710_1_1411) (ec60404_4710_1_5390 m) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_4710_1_5390 m) ec60404_4710_1_1411 Bool.false (nat_lit 1) (nat_lit 2) ec60404_4710_1_1487

private theorem ec60404_4710_1_5573 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m) ec60404_4710_1_343 (ec60404_4710_1_5546 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_415 (ec60404_4710_1_5546 m)

private theorem ec60404_4710_1_5574 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_343 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_498 (ec60404_4710_1_5546 m)

private theorem ec60404_4710_1_5577 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5564 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5564 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_5564 m)

private theorem ec60404_4710_1_5578 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5564 m) ec60404_4710_1_259 (ec60404_4710_1_5564 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_5564 m)

private theorem ec60404_4710_1_5582 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5564 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5564 m) d t :=
  fun (m : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_5564 m)

private theorem ec60404_4710_1_5586 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_343 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_468 (ec60404_4710_1_5546 m)

private theorem ec60404_4710_1_5587 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5564 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5564 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_5564 m)

private theorem ec60404_4710_1_5594 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m) d t :=
  fun (m : Nat) ↦ ec60404_4710_1_490 (ec60404_4710_1_5546 m)

private theorem ec60404_4710_1_5599 :
    ∀ (m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (ec60404_4710_1_5290 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5219 m)

private theorem ec60404_4710_1_5600 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5591 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5591 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5591 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5591 m)

private theorem ec60404_4710_1_5607 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5591 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5591 m)

private theorem ec60404_4710_1_5608 :
    ∀ (j m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5363 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5358 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m)

private theorem ec60404_4710_1_5625 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_177 (ec60404_4710_1_5609 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_177 (ec60404_4710_1_5609 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_177 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_313 (ec60404_4710_1_5609 m)

private theorem ec60404_4710_1_5628 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_177 (ec60404_4710_1_5609 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_177 (ec60404_4710_1_5609 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_177 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_284 (ec60404_4710_1_5609 m)

private theorem ec60404_4710_1_5629 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_177 (ec60404_4710_1_5609 m) ec60404_4710_1_177 (ec60404_4710_1_5609 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_302 (ec60404_4710_1_5609 m)

private theorem ec60404_4710_1_5635 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5290 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5219 m)

private theorem ec60404_4710_1_5636 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5505 j D R m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5638 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5328 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5328 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5478 j D R m))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 5) (ec60404_4710_1_5478 j D R m)) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_228 (ec60404_4710_1_5328 m) (ec60404_4710_1_5478 j D R m)

private theorem ec60404_4710_1_5644 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) T → @LE.le Real Real.instLE (ec60404_4710_1_5513 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE T (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5513 j D R m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE T (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5513 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) T → @LE.le Real Real.instLE T (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5513 j D R m) → @LE.le Real Real.instLE (ec60404_4710_1_5513 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false T) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5513 j D R m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false T) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5513 j D R m))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false T (ec60404_4710_1_5513 j D R m)).2.2.2.2.2

private theorem ec60404_4710_1_5646 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_995 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_5244 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5657 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE (ec60404_4710_1_5584 j D R m T) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5584 j D R m T) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5584 j D R m T) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5584 j D R m T) → @LE.le Real Real.instLE (ec60404_4710_1_5584 j D R m T) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5584 j D R m T)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5584 j D R m T))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ (ec60404_4710_1_235 j (ec60404_4710_1_5584 j D R m T)).2.2.2.2.2

private theorem ec60404_4710_1_5669 :
    ∀ (j D : Nat) (R : Real) (m : Nat), (@LE.le Real Real.instLE (ec60404_4710_1_5328 m) (ec60404_4710_1_5535 j D R m) → False) → (@LT.lt Real Real.instLT (ec60404_4710_1_5535 j D R m) (ec60404_4710_1_5328 m) → False) → False :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec60404_4710_1_5328 m) (ec60404_4710_1_5535 j D R m)

private theorem ec60404_4710_1_5693 :
    ∀ (j m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5696 :
    ∀ (j m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5363 j m)) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5702 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5615 m) ec60404_4710_1_555 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5615 m) ec60404_4710_1_946 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5615 m) (Nat.add ec60404_4710_1_555 ec60404_4710_1_946) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5615 m) ec60404_4710_1_555 ec60404_4710_1_946 Bool.true Bool.false

private theorem ec60404_4710_1_5703 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5180 m).2 (ec60404_4710_1_5646 m)

private theorem ec60404_4710_1_5707 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_352 (ec60404_4710_1_5700 m)

private theorem ec60404_4710_1_5708 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m) ec60404_4710_1_148 (ec60404_4710_1_5700 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_276 (ec60404_4710_1_5700 m)

private theorem ec60404_4710_1_5712 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_349 (ec60404_4710_1_5700 m)

private theorem ec60404_4710_1_5728 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ec60404_4710_1_5002 j D R z (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ @id (ec60404_4710_1_5002 j D R z (ec60404_4710_1_111 m)) (@ec60404_4710_1_178 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z) m (ec60404_4710_1_5227 j D R z m genericMarker).2.1)

private theorem ec60404_4710_1_5736 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5281 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5281 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5281 z m)).2.1 ((ec60404_4710_1_5398 z m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1 ((ec60404_4710_1_4934 z).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules z).1))

private theorem ec60404_4710_1_5743 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec60404_4710_1_5290 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_5360 m) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 3) (ec60404_4710_1_5468 m)

private theorem ec60404_4710_1_5757 :
    ∀ (m : Nat), @LE.le Real Real.instLE ec60404_4710_1_382 (ec60404_4710_1_5213 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_863 (ec60404_4710_1_5213 m) ec60404_4710_1_1477 (ec60404_4710_1_5703 m)

private theorem ec60404_4710_1_5800 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5266 j D R z (nat_lit 2) (ec60404_4710_1_111 m) (ec60404_4710_1_5728 j D R z m genericMarker)

private theorem ec60404_4710_1_5873 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5266 j D R z (nat_lit 1) (ec60404_4710_1_5231 m) (ec60404_4710_1_5800 j D R z m genericMarker)

private theorem ec60404_4710_1_5878 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m) ec60404_4710_1_219 (ec60404_4710_1_5452 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5594 m ec60404_4710_1_219 (ec60404_4710_1_5213 m) (ec60404_4710_1_5452 m) (ec60404_4710_1_5573 m)

private theorem ec60404_4710_1_5879 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5564 m) ec60404_4710_1_148 (ec60404_4710_1_5459 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5582 m ec60404_4710_1_148 (ec60404_4710_1_5213 m) (ec60404_4710_1_5459 m) (ec60404_4710_1_5578 m)

private theorem ec60404_4710_1_5880 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m)) (ec60404_4710_1_5213 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_343 ec60404_4710_1_219) :=
  fun (m : Nat) ↦ ec60404_4710_1_5574 m ec60404_4710_1_219 (ec60404_4710_1_5213 m) (ec60404_4710_1_5452 m) (ec60404_4710_1_5573 m)

private theorem ec60404_4710_1_5883 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5254 j D R z (ec60404_4710_1_111 m) (ec60404_4710_1_5260 j D R z) (ec60404_4710_1_5291 j D R z (nat_lit 3) (ec60404_4710_1_111 m) (ec60404_4710_1_5728 j D R z m genericMarker))

private theorem ec60404_4710_1_5892 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5288 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5288 m)) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5905 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5446 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5390 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec60404_4710_1_5446 m) (ec60404_4710_1_5390 m) Bool.false (nat_lit 1) (nat_lit 2) (ec60404_4710_1_5548 m) (@Eq.refl Bool Bool.true)).1 (ec60404_4710_1_5407 m)

private theorem ec60404_4710_1_5910 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp R) (ec60404_4710_1_5412 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5412 j D R m))) :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (m : Nat) ↦ (ec60404_4710_1_5539 j D R m).2.2.2.2.2.2.2.2.2.2.1 ((ec60404_4710_1_5539 j D R m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false R).1 ((ec60404_4710_1_5436 j D R m).1 (ec60404_4710_1_4805 D hd R hr)))

private theorem ec60404_4710_1_5917 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_177 (ec60404_4710_1_5609 m) ec60404_4710_1_89 (ec60404_4710_1_5456 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_266 (ec60404_4710_1_5609 m) ec60404_4710_1_89 (ec60404_4710_1_5290 m) (ec60404_4710_1_5456 m) (ec60404_4710_1_5629 m)

private theorem ec60404_4710_1_5953 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T) d t :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_421 (ec60404_4710_1_5949 j D R m T)

private theorem ec60404_4710_1_5954 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_492 (ec60404_4710_1_5949 j D R m T)

private theorem ec60404_4710_1_5955 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_408 (ec60404_4710_1_5949 j D R m T)

private theorem ec60404_4710_1_5959 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_472 (ec60404_4710_1_5949 j D R m T)

private theorem ec60404_4710_1_5962 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5957 j D R m T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5957 j D R m T)

private theorem ec60404_4710_1_5963 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5957 j D R m T)

private theorem ec60404_4710_1_5996 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5490 m (ec60404_4710_1_5341 m (ec60404_4710_1_5883 j D R z m genericMarker) (ec60404_4710_1_5244 m))

private theorem ec60404_4710_1_6006 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m) ec60404_4710_1_79 (ec60404_4710_1_5484 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_336 (ec60404_4710_1_5700 m) ec60404_4710_1_79 (ec60404_4710_1_5446 m) (ec60404_4710_1_5484 m) (ec60404_4710_1_5708 m)

private theorem ec60404_4710_1_6010 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5564 m) ec60404_4710_1_79 (ec60404_4710_1_5373 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5582 m ec60404_4710_1_79 ec60404_4710_1_382 (ec60404_4710_1_5373 m) (ec60404_4710_1_5879 m)

private theorem ec60404_4710_1_6012 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5546 m) ec60404_4710_1_84 (ec60404_4710_1_5378 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5594 m ec60404_4710_1_84 ec60404_4710_1_382 (ec60404_4710_1_5378 m) (ec60404_4710_1_5878 m)

private theorem ec60404_4710_1_6013 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_4967 j D R z) (ec60404_4710_1_5382 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5291 j D R z (nat_lit 0) (ec60404_4710_1_5382 m) (ec60404_4710_1_5266 j D R z (nat_lit 0) (ec60404_4710_1_5321 m) (ec60404_4710_1_5873 j D R z m genericMarker))

private theorem ec60404_4710_1_6014 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_4861 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4861 z))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5398 z m).2.2.2.2.2.2.1 ((ec60404_4710_1_5340 z m).1 (ec60404_4710_1_5883 j D R z m genericMarker_1) (ec60404_4710_1_5317 j D R z genericMarker))

private theorem ec60404_4710_1_6018 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5352 m (ec60404_4710_1_5336 m (ec60404_4710_1_5254 j D R z (ec60404_4710_1_5231 m) (ec60404_4710_1_5260 j D R z) (ec60404_4710_1_5291 j D R z (nat_lit 2) (ec60404_4710_1_5231 m) (ec60404_4710_1_5800 j D R z m genericMarker))))

private theorem ec60404_4710_1_6023 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5369 m (ec60404_4710_1_5883 j D R z m genericMarker) (ec60404_4710_1_5646 m)

private theorem ec60404_4710_1_6071 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5421 m (ec60404_4710_1_5400 m (ec60404_4710_1_5254 j D R z (ec60404_4710_1_5321 m) (ec60404_4710_1_5260 j D R z) (ec60404_4710_1_5291 j D R z (nat_lit 1) (ec60404_4710_1_5321 m) (ec60404_4710_1_5873 j D R z m genericMarker))))

private theorem ec60404_4710_1_6092 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5290 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5615 m) (Nat.add (nat_lit 0) ec60404_4710_1_522) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5615 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5290 m) (nat_lit 0) ec60404_4710_1_522 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5615 m)) (ec60404_4710_1_5628 m ec60404_4710_1_89 (ec60404_4710_1_5290 m) (ec60404_4710_1_5456 m) (ec60404_4710_1_5629 m))

private theorem ec60404_4710_1_6099 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)

private theorem ec60404_4710_1_6101 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990869320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990869320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1186 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)

private theorem ec60404_4710_1_6102 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990869320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990869320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1186 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)

private theorem ec60404_4710_1_6103 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990869320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990869320) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) d t :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)

private theorem ec60404_4710_1_6104 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6100 z m)

private theorem ec60404_4710_1_6105 :
    ∀ (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add k l) (Bool.or s t) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6100 z m)

private theorem ec60404_4710_1_6106 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6100 z m)

private theorem ec60404_4710_1_6107 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6100 z m)

private theorem ec60404_4710_1_6108 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6100 z m)

private theorem ec60404_4710_1_6109 :
    ∀ (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.mul (Nat.succ n) k) s :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6100 z m)

private theorem ec60404_4710_1_6111 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6100 z m)

private theorem ec60404_4710_1_6112 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6100 z m)

private theorem ec60404_4710_1_6118 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)) (Nat.add ec60404_4710_1_4510 ec60404_4710_1_4628) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (Nat.add ec60404_4710_1_4510 ec60404_4710_1_4628)) Bool.true → False :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) (Nat.add ec60404_4710_1_4510 ec60404_4710_1_4628)

private theorem ec60404_4710_1_6120 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) ec60404_4710_1_232 ec60404_4710_1_1243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6100 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_1243) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6104 z m ec60404_4710_1_232 ec60404_4710_1_1243

private theorem ec60404_4710_1_6122 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_3345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.mul (Nat.succ (nat_lit 9)) ec60404_4710_1_3345) Bool.false :=
  fun (z m : Nat) ↦ ec60404_4710_1_6109 z m ec60404_4710_1_3345 Bool.false (nat_lit 9)

private theorem ec60404_4710_1_6123 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_4510 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_4628 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_4510 ec60404_4710_1_4628) (Bool.or Bool.true Bool.true) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6105 z m ec60404_4710_1_4510 ec60404_4710_1_4628 Bool.true Bool.true

private theorem ec60404_4710_1_6124 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_3999 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_3970 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_3999 ec60404_4710_1_3970) (Bool.or Bool.true Bool.false) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6105 z m ec60404_4710_1_3999 ec60404_4710_1_3970 Bool.true Bool.false

private theorem ec60404_4710_1_6128 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_3363 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_2829 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_3363 ec60404_4710_1_2829) (Bool.or Bool.false Bool.true) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6105 z m ec60404_4710_1_3363 ec60404_4710_1_2829 Bool.false Bool.true

private theorem ec60404_4710_1_6133 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5290 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5538 m (ec60404_4710_1_6023 j D R z m genericMarker) (ec60404_4710_1_5599 m)

private theorem ec60404_4710_1_6222 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_177 (ec60404_4710_1_5609 m)) ec60404_4710_1_1273 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5360 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_307 (ec60404_4710_1_5609 m) ec60404_4710_1_1273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5360 m) (nat_lit 0) ec60404_4710_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5615 m)) (ec60404_4710_1_5625 m (nat_lit 1) (ec60404_4710_1_5360 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec60404_4710_1_5917 m)) (nat_lit 3) (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_6357 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T) ec60404_4710_1_148 (ec60404_4710_1_5843 j D R m T) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5953 j D R m T ec60404_4710_1_148 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5843 j D R m T) (ec60404_4710_1_5955 j D R m T)

private theorem ec60404_4710_1_6370 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T)) (ec60404_4710_1_5621 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 ec60404_4710_1_148) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5959 j D R m T ec60404_4710_1_148 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5843 j D R m T) (ec60404_4710_1_5955 j D R m T)

private theorem ec60404_4710_1_6424 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5615 m) (Nat.add ec60404_4710_1_417 ec60404_4710_1_436) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5615 m) (ec60404_4710_1_5290 m) (ec60404_4710_1_5425 m) ec60404_4710_1_417 ec60404_4710_1_436 (ec60404_4710_1_5625 m ec60404_4710_1_89 (ec60404_4710_1_5290 m) (ec60404_4710_1_5456 m) (ec60404_4710_1_5629 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5615 m) (ec60404_4710_1_5360 m) ec60404_4710_1_306 (nat_lit 4) (ec60404_4710_1_5628 m (nat_lit 1) (ec60404_4710_1_5360 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec60404_4710_1_5917 m))) (ec60404_4710_1_5743 m)

private theorem ec60404_4710_1_6446 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)

private theorem ec60404_4710_1_6447 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1883 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)

private theorem ec60404_4710_1_6449 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1883 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)

private theorem ec60404_4710_1_6452 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)

private theorem ec60404_4710_1_6454 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6455 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6456 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6457 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6458 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6460 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6461 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6462 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6463 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6466 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6450 j D R z m T)

private theorem ec60404_4710_1_6467 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_1001 ec60404_4710_1_2073 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001) (Nat.mul n ec60404_4710_1_2073) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6466 j D R z m T ec60404_4710_1_1001 ec60404_4710_1_2073

private theorem ec60404_4710_1_6468 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_232 ec60404_4710_1_1949 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_1949) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6466 j D R z m T ec60404_4710_1_232 ec60404_4710_1_1949

private theorem ec60404_4710_1_6490 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T) ec60404_4710_1_79 (ec60404_4710_1_5677 j D R m T) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5953 j D R m T ec60404_4710_1_79 (ec60404_4710_1_5640 j D R m T) (ec60404_4710_1_5677 j D R m T) (ec60404_4710_1_6357 j D R m T)

private theorem ec60404_4710_1_6491 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5640 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 ec60404_4710_1_79) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5954 j D R m T ec60404_4710_1_79 (ec60404_4710_1_5640 j D R m T) (ec60404_4710_1_5677 j D R m T) (ec60404_4710_1_6357 j D R m T)

private theorem ec60404_4710_1_6494 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_1141 (ec60404_4710_1_6040 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_1141 (ec60404_4710_1_5460 z m) (ec60404_4710_1_6040 z m) (ec60404_4710_1_6099 z m)

private theorem ec60404_4710_1_6542 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (ec60404_4710_1_5655 j D R m T) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge T (ec60404_4710_1_5513 j D R m) (ec60404_4710_1_5210 T) (ec60404_4710_1_5633 j D R m) (ec60404_4710_1_5655 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_528 R) (ec60404_4710_1_5480 j D R m) (ec60404_4710_1_1055 R) (ec60404_4710_1_5514 j D R m) (ec60404_4710_1_5633 j D R m) (ec60404_4710_1_52 R R (ec60404_4710_1_813 R) (ec60404_4710_1_800 R) (ec60404_4710_1_1055 R) (ec60404_4710_1_54 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR R (ec60404_4710_1_813 R) ec60404_4710_1_232 (ec60404_4710_1_813 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_4710_1_813 R)))) (ec60404_4710_1_52 R (ec60404_4710_1_5412 j D R m) (ec60404_4710_1_813 R) (ec60404_4710_1_5486 j D R m) (ec60404_4710_1_5514 j D R m) (ec60404_4710_1_54 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_5412 j D R m)) (ec60404_4710_1_511 R (ec60404_4710_1_5486 j D R m) (ec60404_4710_1_5486 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_4710_1_5486 j D R m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL R (ec60404_4710_1_813 R) (ec60404_4710_1_5514 j D R m) (ec60404_4710_1_5576 j D R m) (ec60404_4710_1_511 R (ec60404_4710_1_5514 j D R m) (ec60404_4710_1_5514 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_4710_1_5514 j D R m))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR R (ec60404_4710_1_5210 T) (ec60404_4710_1_5576 j D R m) (ec60404_4710_1_5624 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL T ec60404_4710_1_232 (ec60404_4710_1_5576 j D R m) (ec60404_4710_1_5576 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_4710_1_5576 j D R m))))

private theorem ec60404_4710_1_6544 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)

private theorem ec60404_4710_1_6545 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)

private theorem ec60404_4710_1_6546 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)

private theorem ec60404_4710_1_6547 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)

private theorem ec60404_4710_1_6550 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6551 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6552 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6554 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6555 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6556 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6557 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6558 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6559 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6560 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6548 j D R z m T)

private theorem ec60404_4710_1_6562 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_1001) ec60404_4710_1_2741 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001)) (Nat.mul n ec60404_4710_1_2741) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6557 j D R z m T ec60404_4710_1_1001 ec60404_4710_1_2741

private theorem ec60404_4710_1_6563 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_232 ec60404_4710_1_2659 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_2659) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6558 j D R z m T ec60404_4710_1_232 ec60404_4710_1_2659

private theorem ec60404_4710_1_6573 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)

private theorem ec60404_4710_1_6574 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)

private theorem ec60404_4710_1_6576 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)

private theorem ec60404_4710_1_6577 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)

private theorem ec60404_4710_1_6579 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6580 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6581 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6582 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6583 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6584 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6586 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6587 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6588 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6590 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6592 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_232 ec60404_4710_1_2674 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_2674) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6587 j D R z m T ec60404_4710_1_232 ec60404_4710_1_2674

private theorem ec60404_4710_1_6626 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_1075 (ec60404_4710_1_5993 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_1075 (ec60404_4710_1_5417 m) (ec60404_4710_1_5993 z m) (ec60404_4710_1_6494 z m)

private theorem ec60404_4710_1_6679 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) (Nat.add ec60404_4710_1_500 (nat_lit 0)) Bool.false :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5957 j D R m T) (ec60404_4710_1_5619 j D R m T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_500 (nat_lit 0) (ec60404_4710_1_5954 j D R m T (nat_lit 1) (ec60404_4710_1_5619 j D R m T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6490 j D R m T)) (ec60404_4710_1_5962 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec60404_4710_1_5619 j D R m T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear (ec60404_4710_1_5619 j D R m T) (ec60404_4710_1_5584 j D R m T) Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_4710_1_5584 j D R m T) ec60404_4710_1_365 Bool.false (nat_lit 0) (nat_lit 1) ec60404_4710_1_252)))

private theorem ec60404_4710_1_6681 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5360 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5403 z m))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec60404_4710_1_5403 z m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5404 m (ec60404_4710_1_5403 z m) (ec60404_4710_1_6222 m (ec60404_4710_1_5702 m (ec60404_4710_1_6092 m (ec60404_4710_1_6133 j D R z m genericMarker)) (ec60404_4710_1_6424 m)))

private theorem ec60404_4710_1_6685 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_1031 (ec60404_4710_1_5971 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_1031 (ec60404_4710_1_4948 z) (ec60404_4710_1_5971 z m) (ec60404_4710_1_6626 z m)

private theorem ec60404_4710_1_6688 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5446 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_315 (ec60404_4710_1_5700 m) ec60404_4710_1_1229 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5446 m) (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5705 m)) (ec60404_4710_1_5707 m ec60404_4710_1_79 (ec60404_4710_1_5446 m) (ec60404_4710_1_5484 m) (ec60404_4710_1_5708 m)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5705 m) ec60404_4710_1_450 ec60404_4710_1_951 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5705 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5390 m) (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5705 m)) (ec60404_4710_1_5712 m (nat_lit 1) (ec60404_4710_1_5390 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6006 m)) (ec60404_4710_1_5407 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5705 m) (ec60404_4710_1_5390 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_5446 m)) ec60404_4710_1_329 ec60404_4710_1_682 (ec60404_4710_1_5707 m (nat_lit 1) (ec60404_4710_1_5390 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6006 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5705 m) (ec60404_4710_1_5446 m) ec60404_4710_1_413 (nat_lit 2) (ec60404_4710_1_5712 m ec60404_4710_1_79 (ec60404_4710_1_5446 m) (ec60404_4710_1_5484 m) (ec60404_4710_1_5708 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_5446 m) (ec60404_4710_1_5390 m) Bool.false (nat_lit 1) (nat_lit 1) (ec60404_4710_1_5548 m))))

private theorem ec60404_4710_1_6689 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_422 (ec60404_4710_1_5564 m) (ec60404_4710_1_881 ec60404_4710_1_1782) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5591 m)) (ec60404_4710_1_5577 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6010 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5600 m ec60404_4710_1_855 ec60404_4710_1_1782 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5591 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5607 m) (ec60404_4710_1_5587 m ec60404_4710_1_148 (ec60404_4710_1_5213 m) (ec60404_4710_1_5459 m) (ec60404_4710_1_5578 m)) (ec60404_4710_1_5218 m)) (ec60404_4710_1_5600 m ec60404_4710_1_734 ec60404_4710_1_1374 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5591 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_5607 m) (ec60404_4710_1_5587 m ec60404_4710_1_79 ec60404_4710_1_382 (ec60404_4710_1_5373 m) (ec60404_4710_1_5879 m)) ec60404_4710_1_1954) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5591 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5284 m) ec60404_4710_1_1138 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5591 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_718 ec60404_4710_1_619 (ec60404_4710_1_5577 m ec60404_4710_1_148 (ec60404_4710_1_5213 m) (ec60404_4710_1_5459 m) (ec60404_4710_1_5578 m)) (ec60404_4710_1_5577 m ec60404_4710_1_79 ec60404_4710_1_382 (ec60404_4710_1_5373 m) (ec60404_4710_1_5879 m))) (ec60404_4710_1_5587 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6010 m)) (ec60404_4710_1_5236 m))))

private theorem ec60404_4710_1_6692 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5466 j hj m (ec60404_4710_1_6689 m)

private theorem ec60404_4710_1_6693 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5509 j m (ec60404_4710_1_6692 j hj m)

private theorem ec60404_4710_1_6698 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1795 (ec60404_4710_1_6423 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1795 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6423 j D R z m T) (ec60404_4710_1_6452 j D R z m T)

private theorem ec60404_4710_1_6700 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (m : Nat) ↦ ec60404_4710_1_5510 j D R m (ec60404_4710_1_5608 j m (ec60404_4710_1_6692 j hj m) (ec60404_4710_1_5693 j m)) (ec60404_4710_1_4836 D hd R hr)

private theorem ec60404_4710_1_6702 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R))) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (m : Nat) ↦ ec60404_4710_1_5636 j D R m (ec60404_4710_1_6700 j D hj hd R hr m)

private theorem ec60404_4710_1_6708 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_944 (ec60404_4710_1_5945 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_944 (ec60404_4710_1_4928 z) (ec60404_4710_1_5945 z m) (ec60404_4710_1_6685 z m)

private theorem ec60404_4710_1_6720 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_927 (ec60404_4710_1_5887 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_927 (ec60404_4710_1_5395 m) (ec60404_4710_1_5887 z m) (ec60404_4710_1_6708 z m)

private theorem ec60404_4710_1_6726 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_852 (ec60404_4710_1_5856 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_852 ec60404_4710_1_139 (ec60404_4710_1_5856 z m) (ec60404_4710_1_6720 z m)

private theorem ec60404_4710_1_6732 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2576 (ec60404_4710_1_6535 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2576 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6535 j D R z m T) (ec60404_4710_1_6545 j D R z m T)

private theorem ec60404_4710_1_6733 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1747 (ec60404_4710_1_6416 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1747 (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_6416 j D R z m T) (ec60404_4710_1_6698 j D R z m T)

private theorem ec60404_4710_1_6736 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_743 (ec60404_4710_1_5827 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_743 ec60404_4710_1_131 (ec60404_4710_1_5827 z m) (ec60404_4710_1_6726 z m)

private theorem ec60404_4710_1_6738 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2612 (ec60404_4710_1_6565 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2612 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6565 j D R z m T) (ec60404_4710_1_6576 j D R z m T)

private theorem ec60404_4710_1_6745 :
    ∀ (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_5284 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec60404_4710_1_5213 m)) :=
  fun (m : Nat) ↦ ec60404_4710_1_5414 m (ec60404_4710_1_6689 m) (ec60404_4710_1_452 (ec60404_4710_1_5546 m) (Nat.add ec60404_4710_1_1377 ec60404_4710_1_1118) (ec60404_4710_1_5284 m) (ec60404_4710_1_5273 m) ec60404_4710_1_464 (Nat.mul (nat_lit 2) ec60404_4710_1_790) (ec60404_4710_1_5574 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_6012 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5571 m) (ec60404_4710_1_5213 m) ec60404_4710_1_790 (nat_lit 2) (ec60404_4710_1_5586 m ec60404_4710_1_219 (ec60404_4710_1_5213 m) (ec60404_4710_1_5452 m) (ec60404_4710_1_5573 m))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5571 m) ec60404_4710_1_1377 ec60404_4710_1_1118 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_5571 m) (ec60404_4710_1_5284 m) (ec60404_4710_1_5283 m) ec60404_4710_1_453 ec60404_4710_1_1117 (ec60404_4710_1_5586 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_6012 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5571 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_738 ec60404_4710_1_615 (ec60404_4710_1_5880 m) (ec60404_4710_1_5574 m ec60404_4710_1_84 ec60404_4710_1_382 (ec60404_4710_1_5378 m) (ec60404_4710_1_5878 m))) (ec60404_4710_1_5236 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5571 m) ec60404_4710_1_382 (ec60404_4710_1_5213 m) ec60404_4710_1_579 ec60404_4710_1_738 (ec60404_4710_1_5586 m ec60404_4710_1_84 ec60404_4710_1_382 (ec60404_4710_1_5378 m) (ec60404_4710_1_5878 m)) (ec60404_4710_1_5880 m) (ec60404_4710_1_5757 m))))

private theorem ec60404_4710_1_6746 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_641 (ec60404_4710_1_5726 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_641 (ec60404_4710_1_5453 z m) (ec60404_4710_1_5726 z m) (ec60404_4710_1_6736 z m)

private theorem ec60404_4710_1_6754 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_496 (ec60404_4710_1_5676 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_496 ec60404_4710_1_130 (ec60404_4710_1_5676 z m) (ec60404_4710_1_6746 z m)

private theorem ec60404_4710_1_6765 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_287 (ec60404_4710_1_5605 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_287 ec60404_4710_1_1001 (ec60404_4710_1_5605 z m) (ec60404_4710_1_6754 z m)

private theorem ec60404_4710_1_6766 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1186 ec60404_4710_1_287) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6101 z m ec60404_4710_1_287 ec60404_4710_1_1001 (ec60404_4710_1_5605 z m) (ec60404_4710_1_6754 z m)

private theorem ec60404_4710_1_6769 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1727 (ec60404_4710_1_6411 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1727 (ec60404_4710_1_5232 m) (ec60404_4710_1_6411 j D R z m T) (ec60404_4710_1_6733 j D R z m T)

private theorem ec60404_4710_1_6773 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_183 (ec60404_4710_1_5485 m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_183 (ec60404_4710_1_4936 z) (ec60404_4710_1_5485 m) (ec60404_4710_1_6765 z m)

private theorem ec60404_4710_1_6779 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m) ec60404_4710_1_74 ec60404_4710_1_567 :=
  fun (z m : Nat) ↦ ec60404_4710_1_6103 z m ec60404_4710_1_74 (ec60404_4710_1_5353 m) ec60404_4710_1_567 (ec60404_4710_1_6773 z m)

private theorem ec60404_4710_1_6784 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2546 (ec60404_4710_1_6526 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2546 (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_6526 j D R z m T) (ec60404_4710_1_6732 j D R z m T)

private theorem ec60404_4710_1_6785 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1186 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6101 z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166990869320)) (ec60404_4710_1_6779 z m)

private theorem ec60404_4710_1_6795 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2570 (ec60404_4710_1_6539 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2570 (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_6539 j D R z m T) (ec60404_4710_1_6738 j D R z m T)

private theorem ec60404_4710_1_6796 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1658 (ec60404_4710_1_6408 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1658 (ec60404_4710_1_1015 j) (ec60404_4710_1_6408 j D R z m T) (ec60404_4710_1_6769 j D R z m T)

private theorem ec60404_4710_1_6806 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) (Nat.add ec60404_4710_1_718 ec60404_4710_1_1029) Bool.false :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_5957 j D R m T) (ec60404_4710_1_5621 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5619 j D R m T) (ec60404_4710_1_5640 j D R m T)) ec60404_4710_1_718 ec60404_4710_1_1029 (ec60404_4710_1_5954 j D R m T ec60404_4710_1_148 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5843 j D R m T) (ec60404_4710_1_5955 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5957 j D R m T) (ec60404_4710_1_5619 j D R m T) (ec60404_4710_1_5640 j D R m T) ec60404_4710_1_424 ec60404_4710_1_551 (ec60404_4710_1_5959 j D R m T (nat_lit 1) (ec60404_4710_1_5619 j D R m T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6490 j D R m T)) (ec60404_4710_1_5959 j D R m T ec60404_4710_1_79 (ec60404_4710_1_5640 j D R m T) (ec60404_4710_1_5677 j D R m T) (ec60404_4710_1_6357 j D R m T))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.gapR (ec60404_4710_1_5584 j D R m T) ec60404_4710_1_365 (ec60404_4710_1_133 j) (ec60404_4710_1_5619 j D R m T) (ec60404_4710_1_5621 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5619 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_5601 j D R m T (ec60404_4710_1_133 j)) (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5683 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_5584 j D R m T) (ec60404_4710_1_133 j) (ec60404_4710_1_5655 j D R m T) (ec60404_4710_1_884 j) (ec60404_4710_1_5683 j D R m T) (ec60404_4710_1_6542 j D R m T) (ec60404_4710_1_165 j) (ec60404_4710_1_207 j (ec60404_4710_1_5655 j D R m T) ec60404_4710_1_232 (ec60404_4710_1_5655 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_4710_1_5655 j D R m T)))) (ec60404_4710_1_169 j (ec60404_4710_1_5584 j D R m T) (ec60404_4710_1_884 j) (ec60404_4710_1_5655 j D R m T) (ec60404_4710_1_5683 j D R m T) (ec60404_4710_1_165 j) (ec60404_4710_1_6542 j D R m T) (ec60404_4710_1_675 j (ec60404_4710_1_5655 j D R m T) (ec60404_4710_1_5655 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_4710_1_5655 j D R m T))))))

private theorem ec60404_4710_1_6821 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1573 (ec60404_4710_1_6330 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1573 (ec60404_4710_1_5666 j D R m T) (ec60404_4710_1_6330 j D R z m T) (ec60404_4710_1_6796 j D R z m T)

private theorem ec60404_4710_1_6832 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2518 (ec60404_4710_1_6523 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2518 (ec60404_4710_1_5224 m) (ec60404_4710_1_6523 j D R z m T) (ec60404_4710_1_6784 j D R z m T)

private theorem ec60404_4710_1_6835 :
    ∀ (z m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5417 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5460 z m) ec60404_4710_1_1079) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_1800 ec60404_4710_1_2631) Bool.false :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6100 z m) (ec60404_4710_1_5417 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5460 z m) ec60404_4710_1_1079) ec60404_4710_1_1800 ec60404_4710_1_2631 (ec60404_4710_1_6102 z m ec60404_4710_1_1075 (ec60404_4710_1_5417 m) (ec60404_4710_1_5993 z m) (ec60404_4710_1_6494 z m)) (ec60404_4710_1_6106 z m (ec60404_4710_1_5460 z m) ec60404_4710_1_1079 ec60404_4710_1_1869 ec60404_4710_1_1451 (ec60404_4710_1_6101 z m ec60404_4710_1_1141 (ec60404_4710_1_5460 z m) (ec60404_4710_1_6040 z m) (ec60404_4710_1_6099 z m)) (ec60404_4710_1_6104 z m ec60404_4710_1_1001 ec60404_4710_1_1386 (nat_lit 8) (ec60404_4710_1_6766 z m)))

private theorem ec60404_4710_1_6845 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2549 (ec60404_4710_1_6534 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2549 (ec60404_4710_1_5224 m) (ec60404_4710_1_6534 j D R z m T) (ec60404_4710_1_6795 j D R z m T)

private theorem ec60404_4710_1_6847 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1515 (ec60404_4710_1_6294 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1515 (ec60404_4710_1_5257 m) (ec60404_4710_1_6294 j D R z m T) (ec60404_4710_1_6821 j D R z m T)

private theorem ec60404_4710_1_6868 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1506 (ec60404_4710_1_6249 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1506 (ec60404_4710_1_5395 m) (ec60404_4710_1_6249 j D R z m T) (ec60404_4710_1_6847 j D R z m T)

private theorem ec60404_4710_1_6875 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2470 (ec60404_4710_1_6520 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2470 (ec60404_4710_1_5232 m) (ec60404_4710_1_6520 j D R z m T) (ec60404_4710_1_6832 j D R z m T)

private theorem ec60404_4710_1_6889 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2521 (ec60404_4710_1_6531 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2521 (ec60404_4710_1_5232 m) (ec60404_4710_1_6531 j D R z m T) (ec60404_4710_1_6845 j D R z m T)

private theorem ec60404_4710_1_6892 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1456 (ec60404_4710_1_6235 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1456 (ec60404_4710_1_5361 m) (ec60404_4710_1_6235 j D R z m T) (ec60404_4710_1_6868 j D R z m T)

private theorem ec60404_4710_1_6910 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1401 (ec60404_4710_1_6176 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1401 (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_6176 j D R z m T) (ec60404_4710_1_6892 j D R z m T)

private theorem ec60404_4710_1_6915 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2420 (ec60404_4710_1_6510 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2420 (ec60404_4710_1_5502 m) (ec60404_4710_1_6510 j D R z m T) (ec60404_4710_1_6875 j D R z m T)

private theorem ec60404_4710_1_6927 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2485 (ec60404_4710_1_6524 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2485 (ec60404_4710_1_5502 m) (ec60404_4710_1_6524 j D R z m T) (ec60404_4710_1_6889 j D R z m T)

private theorem ec60404_4710_1_6929 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1332 (ec60404_4710_1_6154 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1332 (ec60404_4710_1_231 j) (ec60404_4710_1_6154 j D R z m T) (ec60404_4710_1_6910 j D R z m T)

private theorem ec60404_4710_1_6944 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1294 (ec60404_4710_1_6068 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1294 (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_6068 j D R z m) (ec60404_4710_1_6929 j D R z m T)

private theorem ec60404_4710_1_6951 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2410 (ec60404_4710_1_6502 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2410 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6502 j D R z m T) (ec60404_4710_1_6915 j D R z m T)

private theorem ec60404_4710_1_6966 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1231 (ec60404_4710_1_6032 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1231 (ec60404_4710_1_5382 m) (ec60404_4710_1_6032 j D R z m) (ec60404_4710_1_6944 j D R z m T)

private theorem ec60404_4710_1_6970 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2435 (ec60404_4710_1_6517 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2435 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6517 j D R z m T) (ec60404_4710_1_6927 j D R z m T)

private theorem ec60404_4710_1_6981 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1196 (ec60404_4710_1_5995 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1196 (ec60404_4710_1_5321 m) (ec60404_4710_1_5995 j D R z m) (ec60404_4710_1_6966 j D R z m T)

private theorem ec60404_4710_1_6985 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2364 (ec60404_4710_1_6499 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2364 (ec60404_4710_1_5178 D R) (ec60404_4710_1_6499 j D R z m T) (ec60404_4710_1_6951 j D R z m T)

private theorem ec60404_4710_1_6989 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1153 (ec60404_4710_1_5969 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1153 (ec60404_4710_1_5231 m) (ec60404_4710_1_5969 j D R z m) (ec60404_4710_1_6981 j D R z m T)

private theorem ec60404_4710_1_6992 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2391 (ec60404_4710_1_6514 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2391 (ec60404_4710_1_5178 D R) (ec60404_4710_1_6514 j D R z m T) (ec60404_4710_1_6970 j D R z m T)

private theorem ec60404_4710_1_6995 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1049 (ec60404_4710_1_5930 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1049 (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5930 j D R z m) (ec60404_4710_1_6989 j D R z m T)

private theorem ec60404_4710_1_6997 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_1349 ec60404_4710_1_2228) (Bool.or Bool.true Bool.true) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6105 z m ec60404_4710_1_1349 ec60404_4710_1_2228 Bool.true Bool.true (ec60404_4710_1_6109 z m ec60404_4710_1_1283 Bool.true (nat_lit 12089258196146291736575929) (ec60404_4710_1_6108 z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_1243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6100 z m)) (ec60404_4710_1_6785 z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec60404_4710_1_6108 z m ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_1432 ec60404_4710_1_1259 (ec60404_4710_1_6107 z m ec60404_4710_1_1001 ec60404_4710_1_1395 (nat_lit 100) (ec60404_4710_1_6102 z m ec60404_4710_1_287 ec60404_4710_1_1001 (ec60404_4710_1_5605 z m) (ec60404_4710_1_6754 z m))) (ec60404_4710_1_6120 z m (nat_lit 70) (ec60404_4710_1_6785 z m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec60404_4710_1_6999 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2339 (ec60404_4710_1_6495 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2339 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6495 j D R z m T) (ec60404_4710_1_6985 j D R z m T)

private theorem ec60404_4710_1_7002 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1025 (ec60404_4710_1_5893 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_1025 (ec60404_4710_1_4948 z) (ec60404_4710_1_5893 j D R z m) (ec60404_4710_1_6995 j D R z m T)

private theorem ec60404_4710_1_7006 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_991 (ec60404_4710_1_5871 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_991 (ec60404_4710_1_4928 z) (ec60404_4710_1_5871 j D R z m) (ec60404_4710_1_7002 j D R z m T)

private theorem ec60404_4710_1_7007 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2351 (ec60404_4710_1_6505 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2351 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6505 j D R z m T) (ec60404_4710_1_6992 j D R z m T)

private theorem ec60404_4710_1_7009 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_897 (ec60404_4710_1_5831 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_897 (ec60404_4710_1_111 z) (ec60404_4710_1_5831 j D R m) (ec60404_4710_1_7006 j D R z m T)

private theorem ec60404_4710_1_7010 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1883 ec60404_4710_1_897) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6447 j D R z m T ec60404_4710_1_897 (ec60404_4710_1_111 z) (ec60404_4710_1_5831 j D R m) (ec60404_4710_1_7006 j D R z m T)

private theorem ec60404_4710_1_7011 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2280 (ec60404_4710_1_6492 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2280 (ec60404_4710_1_137 R) (ec60404_4710_1_6492 j D R z m T) (ec60404_4710_1_6999 j D R z m T)

private theorem ec60404_4710_1_7014 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_862 (ec60404_4710_1_5775 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_862 (ec60404_4710_1_5229 j D R) (ec60404_4710_1_5775 j D R m) (ec60404_4710_1_7009 j D R z m T)

private theorem ec60404_4710_1_7017 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2314 (ec60404_4710_1_6501 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2314 (ec60404_4710_1_137 R) (ec60404_4710_1_6501 j D R z m T) (ec60404_4710_1_7007 j D R z m T)

private theorem ec60404_4710_1_7020 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_778 (ec60404_4710_1_5678 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_778 (ec60404_4710_1_5347 m) (ec60404_4710_1_5678 j D R m) (ec60404_4710_1_7014 j D R z m T)

private theorem ec60404_4710_1_7021 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2226 (ec60404_4710_1_6486 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2226 (ec60404_4710_1_5357 z m) (ec60404_4710_1_6486 j D R z m T) (ec60404_4710_1_7011 j D R z m T)

private theorem ec60404_4710_1_7024 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_591 (ec60404_4710_1_5588 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_591 (ec60404_4710_1_940 j) (ec60404_4710_1_5588 j D R m) (ec60404_4710_1_7020 j D R z m T)

private theorem ec60404_4710_1_7027 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_470 (ec60404_4710_1_5189 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_470 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5189 D R) (ec60404_4710_1_7024 j D R z m T)

private theorem ec60404_4710_1_7030 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2278 (ec60404_4710_1_6498 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2278 (ec60404_4710_1_1015 j) (ec60404_4710_1_6498 j D R z m T) (ec60404_4710_1_7017 j D R z m T)

private theorem ec60404_4710_1_7032 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1883 ec60404_4710_1_340) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6447 j D R z m T ec60404_4710_1_340 ec60404_4710_1_1001 (ec60404_4710_1_5194 D R) (ec60404_4710_1_7027 j D R z m T)

private theorem ec60404_4710_1_7033 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_340 (ec60404_4710_1_5194 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_340 ec60404_4710_1_1001 (ec60404_4710_1_5194 D R) (ec60404_4710_1_7027 j D R z m T)

private theorem ec60404_4710_1_7034 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2183 (ec60404_4710_1_6480 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2183 (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_6480 j D R z m T) (ec60404_4710_1_7021 j D R z m T)

private theorem ec60404_4710_1_7037 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_4710_1_1001) (Nat.mul (nat_lit 1) ec60404_4710_1_2073) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6467 j D R z m T (nat_lit 1) (ec60404_4710_1_7032 j D R z m T)

private theorem ec60404_4710_1_7038 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_162 (ec60404_4710_1_5177 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_162 ec60404_4710_1_364 (ec60404_4710_1_5177 D R) (ec60404_4710_1_7033 j D R z m T)

private theorem ec60404_4710_1_7041 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_82 ec60404_4710_1_554 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6446 j D R z m T ec60404_4710_1_82 (ec60404_4710_1_5204 D R) ec60404_4710_1_554 (ec60404_4710_1_7038 j D R z m T)

private theorem ec60404_4710_1_7042 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2221 (ec60404_4710_1_6489 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2221 (ec60404_4710_1_5666 j D R m T) (ec60404_4710_1_6489 j D R z m T) (ec60404_4710_1_7030 j D R z m T)

private theorem ec60404_4710_1_7046 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2171 (ec60404_4710_1_6476 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2171 (ec60404_4710_1_711 R) (ec60404_4710_1_6476 j D R z m T) (ec60404_4710_1_7034 j D R z m T)

private theorem ec60404_4710_1_7047 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1883 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6447 j D R z m T (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37414441915671114708034680810623805595347451268300900)) (ec60404_4710_1_7041 j D R z m T)

private theorem ec60404_4710_1_7050 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_1949) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6468 j D R z m T (nat_lit 1048576) (ec60404_4710_1_7047 j D R z m T)

private theorem ec60404_4710_1_7051 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_2464 ec60404_4710_1_3528) (Bool.or Bool.false Bool.false) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6105 z m ec60404_4710_1_2464 ec60404_4710_1_3528 Bool.false Bool.false (ec60404_4710_1_6109 z m ec60404_4710_1_2403 Bool.false (nat_lit 9) (ec60404_4710_1_6111 z m (ec60404_4710_1_5395 m) (ec60404_4710_1_5353 m) ec60404_4710_1_1633 ec60404_4710_1_1292 (ec60404_4710_1_6102 z m ec60404_4710_1_927 (ec60404_4710_1_5395 m) (ec60404_4710_1_5887 z m) (ec60404_4710_1_6708 z m)) (ec60404_4710_1_6101 z m ec60404_4710_1_74 (ec60404_4710_1_5353 m) ec60404_4710_1_567 (ec60404_4710_1_6773 z m)) (ec60404_4710_1_5635 m))) (ec60404_4710_1_6105 z m ec60404_4710_1_2534 ec60404_4710_1_2382 Bool.false Bool.false (ec60404_4710_1_6109 z m ec60404_4710_1_2494 Bool.false (nat_lit 9) (ec60404_4710_1_6112 z m (ec60404_4710_1_4936 z) (ec60404_4710_1_4943 z) ec60404_4710_1_1314 ec60404_4710_1_1705 (ec60404_4710_1_6102 z m ec60404_4710_1_183 (ec60404_4710_1_4936 z) (ec60404_4710_1_5485 m) (ec60404_4710_1_6765 z m)) (ec60404_4710_1_6102 z m ec60404_4710_1_944 (ec60404_4710_1_4928 z) (ec60404_4710_1_5945 z m) (ec60404_4710_1_6685 z m)) (ec60404_4710_1_4935 z))) (ec60404_4710_1_6109 z m ec60404_4710_1_2337 Bool.false (nat_lit 19) (ec60404_4710_1_6112 z m ec60404_4710_1_130 ec60404_4710_1_1001 ec60404_4710_1_1436 ec60404_4710_1_1386 (ec60404_4710_1_6102 z m ec60404_4710_1_496 ec60404_4710_1_130 (ec60404_4710_1_5676 z m) (ec60404_4710_1_6746 z m)) (ec60404_4710_1_6766 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

private theorem ec60404_4710_1_7052 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2200 (ec60404_4710_1_6484 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2200 (ec60404_4710_1_5357 z m) (ec60404_4710_1_6484 j D R z m T) (ec60404_4710_1_7042 j D R z m T)

private theorem ec60404_4710_1_7053 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2108 (ec60404_4710_1_6469 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2108 (ec60404_4710_1_5281 z m) (ec60404_4710_1_6469 j D R z m T) (ec60404_4710_1_7046 j D R z m T)

private theorem ec60404_4710_1_7057 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2066 (ec60404_4710_1_6429 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2066 (ec60404_4710_1_5328 m) (ec60404_4710_1_6429 j D R z m T) (ec60404_4710_1_7053 j D R z m T)

private theorem ec60404_4710_1_7058 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2156 (ec60404_4710_1_6475 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2156 (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_6475 j D R z m T) (ec60404_4710_1_7052 j D R z m T)

private theorem ec60404_4710_1_7071 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5552 j D R m) ec60404_4710_1_4296 → @Eq Real (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_5552 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3488 ec60404_4710_1_4296) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6582 j D R z m T (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_5552 j D R m) ec60404_4710_1_3488 ec60404_4710_1_4296 (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2156 (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_6475 j D R z m T) (ec60404_4710_1_7052 j D R z m T))

private theorem ec60404_4710_1_7082 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_1015 j) ec60404_4710_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2765 ec60404_4710_1_2016) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6457 j D R z m T (ec60404_4710_1_1015 j) ec60404_4710_1_364 ec60404_4710_1_2765 ec60404_4710_1_2016 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1658 (ec60404_4710_1_1015 j) (ec60404_4710_1_6408 j D R z m T) (ec60404_4710_1_6769 j D R z m T)) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_162 ec60404_4710_1_364 (ec60404_4710_1_5177 D R) (ec60404_4710_1_7033 j D R z m T))

private theorem ec60404_4710_1_7088 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5593 j D R m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_2043) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_2043 (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_6420 j D R z m T) (ec60404_4710_1_7057 j D R z m T)

private theorem ec60404_4710_1_7089 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_5593 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_2043) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2043 (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_6420 j D R z m T) (ec60404_4710_1_7057 j D R z m T)

private theorem ec60404_4710_1_7090 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2043 (ec60404_4710_1_6420 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2043 (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_6420 j D R z m T) (ec60404_4710_1_7057 j D R z m T)

private theorem ec60404_4710_1_7100 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_711 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_2115) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2115 (ec60404_4710_1_711 R) (ec60404_4710_1_6473 j D R z m T) (ec60404_4710_1_7058 j D R z m T)

private theorem ec60404_4710_1_7101 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2115 (ec60404_4710_1_6473 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2115 (ec60404_4710_1_711 R) (ec60404_4710_1_6473 j D R z m T) (ec60404_4710_1_7058 j D R z m T)

private theorem ec60404_4710_1_7134 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5598 j D R m) ec60404_4710_1_4242 → @Eq Real (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_5598 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3400 ec60404_4710_1_4242) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6550 j D R z m T (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_5598 j D R m) ec60404_4710_1_3400 ec60404_4710_1_4242 (ec60404_4710_1_7088 j D R z m T)

private theorem ec60404_4710_1_7141 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5515 j D R m) ec60404_4710_1_3479 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_711 R) (ec60404_4710_1_5515 j D R m)) (Nat.add ec60404_4710_1_3467 ec60404_4710_1_3479) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6583 j D R z m T (ec60404_4710_1_711 R) (ec60404_4710_1_5515 j D R m) ec60404_4710_1_3467 ec60404_4710_1_3479 (ec60404_4710_1_7100 j D R z m T)

private theorem ec60404_4710_1_7145 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5382 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2387 ec60404_4710_1_2511) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6460 j D R z m T (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5382 m) ec60404_4710_1_2387 ec60404_4710_1_2511 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1049 (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5930 j D R z m) (ec60404_4710_1_6989 j D R z m T)) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1231 (ec60404_4710_1_5382 m) (ec60404_4710_1_6032 j D R z m) (ec60404_4710_1_6944 j D R z m T))

private theorem ec60404_4710_1_7149 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_2002 (ec60404_4710_1_6418 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_2002 (ec60404_4710_1_5214 T) (ec60404_4710_1_6418 j D R z m T) (ec60404_4710_1_7090 j D R z m T)

private theorem ec60404_4710_1_7150 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_5214 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_2002) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2002 (ec60404_4710_1_5214 T) (ec60404_4710_1_6418 j D R z m T) (ec60404_4710_1_7090 j D R z m T)

private theorem ec60404_4710_1_7156 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2387 ec60404_4710_1_2511) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_7145 j D R z m T (ec60404_4710_1_6013 j D R z m genericMarker)

private theorem ec60404_4710_1_7166 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5281 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_2080) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2080 (ec60404_4710_1_5281 z m) (ec60404_4710_1_6451 j D R z m T) (ec60404_4710_1_7101 j D R z m T)

private theorem ec60404_4710_1_7168 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2080 (ec60404_4710_1_6451 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2080 (ec60404_4710_1_5281 z m) (ec60404_4710_1_6451 j D R z m T) (ec60404_4710_1_7101 j D R z m T)

private theorem ec60404_4710_1_7172 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5361 m) (ec60404_4710_1_5413 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3686 ec60404_4710_1_2627) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6462 j D R z m T (ec60404_4710_1_5413 m) (ec60404_4710_1_5361 m) ec60404_4710_1_3686 ec60404_4710_1_2627 (ec60404_4710_1_6455 j D R z m T (ec60404_4710_1_5231 m) (ec60404_4710_1_5232 m) ec60404_4710_1_2440 ec60404_4710_1_2795 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1153 (ec60404_4710_1_5231 m) (ec60404_4710_1_5969 j D R z m) (ec60404_4710_1_6981 j D R z m T)) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1727 (ec60404_4710_1_5232 m) (ec60404_4710_1_6411 j D R z m T) (ec60404_4710_1_6733 j D R z m T))) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1456 (ec60404_4710_1_5361 m) (ec60404_4710_1_6235 j D R z m T) (ec60404_4710_1_6868 j D R z m T))

private theorem ec60404_4710_1_7175 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5257 m) ec60404_4710_1_1086) (Nat.add ec60404_4710_1_2694 ec60404_4710_1_2114) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6463 j D R z m T (ec60404_4710_1_5257 m) ec60404_4710_1_1086 ec60404_4710_1_2694 ec60404_4710_1_2114 (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1515 (ec60404_4710_1_5257 m) (ec60404_4710_1_6294 j D R z m T) (ec60404_4710_1_6821 j D R z m T)) (ec60404_4710_1_7037 j D R z m T)

private theorem ec60404_4710_1_7178 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3686 ec60404_4710_1_2627) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_7172 j D R z m T (ec60404_4710_1_5996 j D R z m genericMarker)

private theorem ec60404_4710_1_7185 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec60404_4710_1_3523) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3523 Bool.true (nat_lit 112589990684262399) (ec60404_4710_1_7156 j D R z m genericMarker T)

private theorem ec60404_4710_1_7195 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5593 j D R m) ec60404_4710_1_3394 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5214 T) (ec60404_4710_1_5593 j D R m)) (Nat.add ec60404_4710_1_3372 ec60404_4710_1_3394) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6554 j D R z m T (ec60404_4710_1_5214 T) (ec60404_4710_1_5593 j D R m) ec60404_4710_1_3372 ec60404_4710_1_3394 (ec60404_4710_1_7150 j D R z m T)

private theorem ec60404_4710_1_7197 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4086) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_4086 Bool.false (nat_lit 26214399) (ec60404_4710_1_7178 j D R z m genericMarker T)

private theorem ec60404_4710_1_7208 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_379 ec60404_4710_1_2716 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5281 z m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3434 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6583 j D R z m T (ec60404_4710_1_5281 z m) ec60404_4710_1_379 ec60404_4710_1_3434 ec60404_4710_1_2716 (ec60404_4710_1_7166 j D R z m T)

private theorem ec60404_4710_1_7210 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_3814 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3566 ec60404_4710_1_3814) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3566 ec60404_4710_1_3814 Bool.true Bool.false (ec60404_4710_1_7185 j D R z m genericMarker T)

private theorem ec60404_4710_1_7212 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1945 (ec60404_4710_1_6413 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1945 (ec60404_4710_1_5360 m) (ec60404_4710_1_6413 j D R z m T) (ec60404_4710_1_7149 j D R z m T)

private theorem ec60404_4710_1_7214 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_5360 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_1945) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_1945 (ec60404_4710_1_5360 m) (ec60404_4710_1_6413 j D R z m T) (ec60404_4710_1_7149 j D R z m T)

private theorem ec60404_4710_1_7228 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5328 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_2023) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2023 (ec60404_4710_1_5328 m) (ec60404_4710_1_6426 j D R z m T) (ec60404_4710_1_7168 j D R z m T)

private theorem ec60404_4710_1_7229 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2023 (ec60404_4710_1_6426 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2023 (ec60404_4710_1_5328 m) (ec60404_4710_1_6426 j D R z m T) (ec60404_4710_1_7168 j D R z m T)

private theorem ec60404_4710_1_7255 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5462 z m)) (Nat.mul (nat_lit 256) ec60404_4710_1_3190) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (Nat.add ec60404_4710_1_4838 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_3190) ec60404_4710_1_3351)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) ec60404_4710_1_4838 s → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_4838 (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) ec60404_4710_1_3351 (Nat.mul (nat_lit 256) ec60404_4710_1_3190) (ec60404_4710_1_7214 j D R z m T)

private theorem ec60404_4710_1_7265 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5461 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_1882) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_1882 (ec60404_4710_1_5461 m) (ec60404_4710_1_6402 j D R z m T) (ec60404_4710_1_7212 j D R z m T)

private theorem ec60404_4710_1_7267 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1882 (ec60404_4710_1_6402 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1882 (ec60404_4710_1_5461 m) (ec60404_4710_1_6402 j D R z m T) (ec60404_4710_1_7212 j D R z m T)

private theorem ec60404_4710_1_7283 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5593 j D R m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1977) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1977 (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_6419 j D R z m T) (ec60404_4710_1_7229 j D R z m T)

private theorem ec60404_4710_1_7284 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1977 (ec60404_4710_1_6419 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1977 (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_6419 j D R z m T) (ec60404_4710_1_7229 j D R z m T)

private theorem ec60404_4710_1_7285 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5593 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1977) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1977 (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_6419 j D R z m T) (ec60404_4710_1_7229 j D R z m T)

private theorem ec60404_4710_1_7292 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_135) ec60404_4710_1_2792 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5461 m) ec60404_4710_1_135)) (Nat.add ec60404_4710_1_3336 ec60404_4710_1_2792) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6552 j D R z m T (ec60404_4710_1_5461 m) ec60404_4710_1_135 ec60404_4710_1_3336 ec60404_4710_1_2792 (ec60404_4710_1_7265 j D R z m T)

private theorem ec60404_4710_1_7305 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4936 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_1835) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_1835 (ec60404_4710_1_4936 z) (ec60404_4710_1_6355 j D R z m T) (ec60404_4710_1_7267 j D R z m T)

private theorem ec60404_4710_1_7307 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1835 (ec60404_4710_1_6355 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1835 (ec60404_4710_1_4936 z) (ec60404_4710_1_6355 j D R z m T) (ec60404_4710_1_7267 j D R z m T)

private theorem ec60404_4710_1_7308 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5598 j D R m) ec60404_4710_1_4240 → @Eq Real (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_5598 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3391 ec60404_4710_1_4240) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6582 j D R z m T (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_5598 j D R m) ec60404_4710_1_3391 ec60404_4710_1_4240 (ec60404_4710_1_7283 j D R z m T)

private theorem ec60404_4710_1_7316 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_4906 z) (ec60404_4710_1_5272 j D R z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2315 ec60404_4710_1_2409) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6457 j D R z m T (ec60404_4710_1_4906 z) (ec60404_4710_1_5272 j D R z) ec60404_4710_1_2315 ec60404_4710_1_2409 (ec60404_4710_1_6454 j D R z m T (ec60404_4710_1_111 z) ec60404_4710_1_2301 (nat_lit 1048576) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_897 (ec60404_4710_1_111 z) (ec60404_4710_1_5831 j D R m) (ec60404_4710_1_7006 j D R z m T))) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1049 (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5930 j D R z m) (ec60404_4710_1_6989 j D R z m T))

private theorem ec60404_4710_1_7317 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2315 ec60404_4710_1_2409) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7316 j D R z m T (ec60404_4710_1_5280 j D R z)

private theorem ec60404_4710_1_7319 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5214 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1935) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1935 (ec60404_4710_1_5214 T) (ec60404_4710_1_6414 j D R z m T) (ec60404_4710_1_7284 j D R z m T)

private theorem ec60404_4710_1_7320 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1935 (ec60404_4710_1_6414 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1935 (ec60404_4710_1_5214 T) (ec60404_4710_1_6414 j D R z m T) (ec60404_4710_1_7284 j D R z m T)

private theorem ec60404_4710_1_7321 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_5395 m) (ec60404_4710_1_5580 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2663 ec60404_4710_1_3589) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6457 j D R z m T (ec60404_4710_1_5395 m) (ec60404_4710_1_5580 j D R m) ec60404_4710_1_2663 ec60404_4710_1_3589 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1506 (ec60404_4710_1_5395 m) (ec60404_4710_1_6249 j D R z m T) (ec60404_4710_1_6847 j D R z m T)) (ec60404_4710_1_6463 j D R z m T (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1057 ec60404_4710_1_2826 ec60404_4710_1_2118 (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1747 (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_6416 j D R z m T) (ec60404_4710_1_6698 j D R z m T)) (ec60404_4710_1_6467 j D R z m T (nat_lit 5) (ec60404_4710_1_7032 j D R z m T)))

private theorem ec60404_4710_1_7325 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_137 R) (ec60404_4710_1_5479 j D R m)) (Nat.add ec60404_4710_1_3526 ec60404_4710_1_3563) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6554 j D R z m T (ec60404_4710_1_137 R) (ec60404_4710_1_5479 j D R m) ec60404_4710_1_3526 ec60404_4710_1_3563 (ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2280 (ec60404_4710_1_137 R) (ec60404_4710_1_6492 j D R z m T) (ec60404_4710_1_6999 j D R z m T)) (ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2339 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6495 j D R z m T) (ec60404_4710_1_6985 j D R z m T))

private theorem ec60404_4710_1_7331 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec60404_4710_1_3408) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3408 Bool.false (nat_lit 112589990684262399) (ec60404_4710_1_7317 j D R z m T)

private theorem ec60404_4710_1_7337 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1754 (ec60404_4710_1_6335 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1754 (ec60404_4710_1_5290 m) (ec60404_4710_1_6335 j D R z m T) (ec60404_4710_1_7307 j D R z m T)

private theorem ec60404_4710_1_7341 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_5651 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3655 ec60404_4710_1_2555) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6462 j D R z m T (ec60404_4710_1_5651 j D R m T) (ec60404_4710_1_5645 j D R m T) ec60404_4710_1_3655 ec60404_4710_1_2555 (ec60404_4710_1_6455 j D R z m T (ec60404_4710_1_231 j) (ec60404_4710_1_5613 j D R m T) ec60404_4710_1_2578 ec60404_4710_1_2602 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1332 (ec60404_4710_1_231 j) (ec60404_4710_1_6154 j D R z m T) (ec60404_4710_1_6910 j D R z m T)) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1401 (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_6176 j D R z m T) (ec60404_4710_1_6892 j D R z m T))) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1294 (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_6068 j D R z m) (ec60404_4710_1_6929 j D R z m T))

private theorem ec60404_4710_1_7350 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5593 j D R m) ec60404_4710_1_3390 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5214 T) (ec60404_4710_1_5593 j D R m)) (Nat.add ec60404_4710_1_3369 ec60404_4710_1_3390) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6583 j D R z m T (ec60404_4710_1_5214 T) (ec60404_4710_1_5593 j D R m) ec60404_4710_1_3369 ec60404_4710_1_3390 (ec60404_4710_1_7319 j D R z m T)

private theorem ec60404_4710_1_7352 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4431 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3449 ec60404_4710_1_4431) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3449 ec60404_4710_1_4431 Bool.false Bool.true (ec60404_4710_1_7331 j D R z m T)

private theorem ec60404_4710_1_7367 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5360 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1890) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1890 (ec60404_4710_1_5360 m) (ec60404_4710_1_6409 j D R z m T) (ec60404_4710_1_7320 j D R z m T)

private theorem ec60404_4710_1_7368 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1890 (ec60404_4710_1_6409 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1890 (ec60404_4710_1_5360 m) (ec60404_4710_1_6409 j D R z m T) (ec60404_4710_1_7320 j D R z m T)

private theorem ec60404_4710_1_7385 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_5613 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_1726) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_1726 (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_6252 j D R z m T) (ec60404_4710_1_7337 j D R z m T)

private theorem ec60404_4710_1_7386 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1726 (ec60404_4710_1_6252 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1726 (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_6252 j D R z m T) (ec60404_4710_1_7337 j D R z m T)

private theorem ec60404_4710_1_7387 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5613 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_1726) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_1726 (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_6252 j D R z m T) (ec60404_4710_1_7337 j D R z m T)

private theorem ec60404_4710_1_7388 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5229 j D R) (ec60404_4710_1_111 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2251 ec60404_4710_1_2275) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6460 j D R z m T (ec60404_4710_1_5229 j D R) (ec60404_4710_1_111 z) ec60404_4710_1_2251 ec60404_4710_1_2275 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_862 (ec60404_4710_1_5229 j D R) (ec60404_4710_1_5775 j D R m) (ec60404_4710_1_7009 j D R z m T)) (ec60404_4710_1_7010 j D R z m T)

private theorem ec60404_4710_1_7391 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2251 ec60404_4710_1_2275) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_7388 j D R z m T (ec60404_4710_1_5303 j D R z genericMarker)

private theorem ec60404_4710_1_7399 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_137 R) (ec60404_4710_1_5479 j D R m)) (Nat.add ec60404_4710_1_3578 ec60404_4710_1_3588) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6583 j D R z m T (ec60404_4710_1_137 R) (ec60404_4710_1_5479 j D R m) ec60404_4710_1_3578 ec60404_4710_1_3588 (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2314 (ec60404_4710_1_137 R) (ec60404_4710_1_6501 j D R z m T) (ec60404_4710_1_7007 j D R z m T)) (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2351 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6505 j D R z m T) (ec60404_4710_1_6992 j D R z m T))

private theorem ec60404_4710_1_7404 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5462 z m)) (Nat.mul (nat_lit 256) ec60404_4710_1_3230) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (Nat.add ec60404_4710_1_4841 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_3230) ec60404_4710_1_3361)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_4841 s → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_4841 (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) ec60404_4710_1_3361 (Nat.mul (nat_lit 256) ec60404_4710_1_3230) (ec60404_4710_1_7367 j D R z m T)

private theorem ec60404_4710_1_7408 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 24)) ec60404_4710_1_3319) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3319 Bool.true (nat_lit 24) (ec60404_4710_1_7391 j D R z genericMarker m T)

private theorem ec60404_4710_1_7416 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5461 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1792) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1792 (ec60404_4710_1_5461 m) (ec60404_4710_1_6369 j D R z m T) (ec60404_4710_1_7368 j D R z m T)

private theorem ec60404_4710_1_7418 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1792 (ec60404_4710_1_6369 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1792 (ec60404_4710_1_5461 m) (ec60404_4710_1_6369 j D R z m T) (ec60404_4710_1_7368 j D R z m T)

private theorem ec60404_4710_1_7422 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5648 j D R m T) ec60404_4710_1_4184 → @Eq Real (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_5648 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3282 ec60404_4710_1_4184) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6550 j D R z m T (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_5648 j D R m T) ec60404_4710_1_3282 ec60404_4710_1_4184 (ec60404_4710_1_7387 j D R z m T)

private theorem ec60404_4710_1_7428 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_3135 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3347 ec60404_4710_1_3135) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3347 ec60404_4710_1_3135 Bool.true Bool.true (ec60404_4710_1_7408 j D R z genericMarker m T)

private theorem ec60404_4710_1_7430 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1632 (ec60404_4710_1_6244 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1632 (ec60404_4710_1_231 j) (ec60404_4710_1_6244 j D R z m T) (ec60404_4710_1_7386 j D R z m T)

private theorem ec60404_4710_1_7431 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_231 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_1632) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_1632 (ec60404_4710_1_231 j) (ec60404_4710_1_6244 j D R z m T) (ec60404_4710_1_7386 j D R z m T)

private theorem ec60404_4710_1_7433 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2472 ec60404_4710_1_2006) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6463 j D R z m T (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_2472 ec60404_4710_1_2006 (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1196 (ec60404_4710_1_5321 m) (ec60404_4710_1_5995 j D R z m) (ec60404_4710_1_6966 j D R z m T)) (ec60404_4710_1_7050 j D R z m T)

private theorem ec60404_4710_1_7439 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_135) ec60404_4710_1_2819 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5461 m) ec60404_4710_1_135)) (Nat.add ec60404_4710_1_3344 ec60404_4710_1_2819) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6581 j D R z m T (ec60404_4710_1_5461 m) ec60404_4710_1_135 ec60404_4710_1_3344 ec60404_4710_1_2819 (ec60404_4710_1_7416 j D R z m T)

private theorem ec60404_4710_1_7443 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2451 ec60404_4710_1_2006) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6463 j D R z m T (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_2451 ec60404_4710_1_2006 (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1153 (ec60404_4710_1_5231 m) (ec60404_4710_1_5969 j D R z m) (ec60404_4710_1_6981 j D R z m T)) (ec60404_4710_1_7050 j D R z m T)

private theorem ec60404_4710_1_7450 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5613 j D R m T) ec60404_4710_1_3280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_231 j) (ec60404_4710_1_5613 j D R m T)) (Nat.add ec60404_4710_1_3259 ec60404_4710_1_3280) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6554 j D R z m T (ec60404_4710_1_231 j) (ec60404_4710_1_5613 j D R m T) ec60404_4710_1_3259 ec60404_4710_1_3280 (ec60404_4710_1_7431 j D R z m T)

private theorem ec60404_4710_1_7451 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1767 (ec60404_4710_1_6338 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1767 (ec60404_4710_1_4936 z) (ec60404_4710_1_6338 j D R z m T) (ec60404_4710_1_7418 j D R z m T)

private theorem ec60404_4710_1_7452 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4936 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1767) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1767 (ec60404_4710_1_4936 z) (ec60404_4710_1_6338 j D R z m T) (ec60404_4710_1_7418 j D R z m T)

private theorem ec60404_4710_1_7459 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_5645 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_1592) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_1592 (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_6199 j D R z m) (ec60404_4710_1_7430 j D R z m T)

private theorem ec60404_4710_1_7460 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1592 (ec60404_4710_1_6199 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1592 (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_6199 j D R z m) (ec60404_4710_1_7430 j D R z m T)

private theorem ec60404_4710_1_7461 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5645 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_1592) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_1592 (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_6199 j D R z m) (ec60404_4710_1_7430 j D R z m T)

private theorem ec60404_4710_1_7462 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m)) (Nat.add ec60404_4710_1_2170 ec60404_4710_1_2202) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6463 j D R z m T (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m) ec60404_4710_1_2170 ec60404_4710_1_2202 (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_591 (ec60404_4710_1_940 j) (ec60404_4710_1_5588 j D R m) (ec60404_4710_1_7020 j D R z m T)) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_778 (ec60404_4710_1_5347 m) (ec60404_4710_1_5678 j D R m) (ec60404_4710_1_7014 j D R z m T))

private theorem ec60404_4710_1_7482 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5651 j D R m T) ec60404_4710_1_4083 → @Eq Real (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_5651 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3242 ec60404_4710_1_4083) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6550 j D R z m T (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_5651 j D R m T) ec60404_4710_1_3242 ec60404_4710_1_4083 (ec60404_4710_1_7461 j D R z m T)

private theorem ec60404_4710_1_7488 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1702 (ec60404_4710_1_6303 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1702 (ec60404_4710_1_5290 m) (ec60404_4710_1_6303 j D R z m T) (ec60404_4710_1_7451 j D R z m T)

private theorem ec60404_4710_1_7491 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5535 j D R m) (ec60404_4710_1_5328 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3601 ec60404_4710_1_3410) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6559 j D R z m T (ec60404_4710_1_5535 j D R m) (ec60404_4710_1_5328 m) ec60404_4710_1_3601 ec60404_4710_1_3410 (ec60404_4710_1_6557 j D R z m T (ec60404_4710_1_5478 j D R m) ec60404_4710_1_3594 (nat_lit 32) (ec60404_4710_1_6547 j D R z m T ec60404_4710_1_2410 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6502 j D R z m T) (ec60404_4710_1_6915 j D R z m T))) (ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2066 (ec60404_4710_1_5328 m) (ec60404_4710_1_6429 j D R z m T) (ec60404_4710_1_7053 j D R z m T))

private theorem ec60404_4710_1_7493 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5403 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_1545) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_1545 (ec60404_4710_1_5403 z m) (ec60404_4710_1_6144 j D R z m) (ec60404_4710_1_7460 j D R z m T)

private theorem ec60404_4710_1_7495 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1545 (ec60404_4710_1_6144 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1545 (ec60404_4710_1_5403 z m) (ec60404_4710_1_6144 j D R z m) (ec60404_4710_1_7460 j D R z m T)

private theorem ec60404_4710_1_7501 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2323 ec60404_4710_1_2006) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6463 j D R z m T (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_2323 ec60404_4710_1_2006 (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_991 (ec60404_4710_1_4928 z) (ec60404_4710_1_5871 j D R z m) (ec60404_4710_1_7002 j D R z m T)) (ec60404_4710_1_7050 j D R z m T)

private theorem ec60404_4710_1_7517 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5403 z m))) (Nat.mul (nat_lit 256) ec60404_4710_1_3190) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6557 j D R z m T (ec60404_4710_1_5403 z m) ec60404_4710_1_3190 (nat_lit 256) (ec60404_4710_1_7493 j D R z m T)

private theorem ec60404_4710_1_7520 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6450 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2275 ec60404_4710_1_2006) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6463 j D R z m T (ec60404_4710_1_111 z) ec60404_4710_1_379 ec60404_4710_1_2275 ec60404_4710_1_2006 (ec60404_4710_1_7010 j D R z m T) (ec60404_4710_1_7050 j D R z m T)

private theorem ec60404_4710_1_7526 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_5195 D R) (ec60404_4710_1_5229 j D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2039 ec60404_4710_1_2238) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6457 j D R z m T (ec60404_4710_1_5195 D R) (ec60404_4710_1_5229 j D R) ec60404_4710_1_2039 ec60404_4710_1_2238 (ec60404_4710_1_6454 j D R z m T (ec60404_4710_1_5204 D R) ec60404_4710_1_1974 (nat_lit 1048576) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_82 (ec60404_4710_1_5204 D R) ec60404_4710_1_554 (ec60404_4710_1_7038 j D R z m T))) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_862 (ec60404_4710_1_5229 j D R) (ec60404_4710_1_5775 j D R m) (ec60404_4710_1_7009 j D R z m T))

private theorem ec60404_4710_1_7527 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2039 ec60404_4710_1_2238) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7526 j D R z m T (ec60404_4710_1_5220 j D R)

private theorem ec60404_4710_1_7530 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1472 (ec60404_4710_1_6088 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1472 (ec60404_4710_1_5475 z m) (ec60404_4710_1_6088 j D R z m) (ec60404_4710_1_7495 j D R z m T)

private theorem ec60404_4710_1_7534 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1677 (ec60404_4710_1_6243 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1677 (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_6243 j D R z m T) (ec60404_4710_1_7488 j D R z m T)

private theorem ec60404_4710_1_7535 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5613 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1677) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1677 (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_6243 j D R z m T) (ec60404_4710_1_7488 j D R z m T)

private theorem ec60404_4710_1_7536 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5613 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1677) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1677 (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_6243 j D R z m T) (ec60404_4710_1_7488 j D R z m T)

private theorem ec60404_4710_1_7545 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 24)) ec60404_4710_1_3174) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3174 Bool.false (nat_lit 24) (ec60404_4710_1_7527 j D R z m T)

private theorem ec60404_4710_1_7562 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_1015 j) ec60404_4710_1_3562 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_1015 j)) (Nat.add ec60404_4710_1_3290 ec60404_4710_1_3562) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6583 j D R z m T (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_1015 j) ec60404_4710_1_3290 ec60404_4710_1_3562 (ec60404_4710_1_7536 j D R z m T)

private theorem ec60404_4710_1_7563 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1443 (ec60404_4710_1_6053 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1443 (ec60404_4710_1_5382 m) (ec60404_4710_1_6053 j D R z m) (ec60404_4710_1_7530 j D R z m T)

private theorem ec60404_4710_1_7564 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5382 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_1443) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_1443 (ec60404_4710_1_5382 m) (ec60404_4710_1_6053 j D R z m) (ec60404_4710_1_7530 j D R z m T)

private theorem ec60404_4710_1_7567 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5648 j D R m T) ec60404_4710_1_4181 → @Eq Real (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_5648 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3286 ec60404_4710_1_4181) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6582 j D R z m T (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_5648 j D R m T) ec60404_4710_1_3286 ec60404_4710_1_4181 (ec60404_4710_1_7535 j D R z m T)

private theorem ec60404_4710_1_7578 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1591 (ec60404_4710_1_6200 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1591 (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_6200 j D R z m) (ec60404_4710_1_7534 j D R z m T)

private theorem ec60404_4710_1_7579 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5645 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1591) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1591 (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_6200 j D R z m) (ec60404_4710_1_7534 j D R z m T)

private theorem ec60404_4710_1_7580 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5645 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1591) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1591 (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_6200 j D R z m) (ec60404_4710_1_7534 j D R z m T)

private theorem ec60404_4710_1_7582 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3566 ec60404_4710_1_3814) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_7210 j D R z m genericMarker T (ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3786 Bool.false (nat_lit 26214399) (ec60404_4710_1_6458 j D R z m T (ec60404_4710_1_5257 m) (ec60404_4710_1_5232 m) ec60404_4710_1_2683 ec60404_4710_1_2784 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1515 (ec60404_4710_1_5257 m) (ec60404_4710_1_6294 j D R z m T) (ec60404_4710_1_6821 j D R z m T)) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1727 (ec60404_4710_1_5232 m) (ec60404_4710_1_6411 j D R z m T) (ec60404_4710_1_6733 j D R z m T)) (ec60404_4710_1_5409 m)))

private theorem ec60404_4710_1_7595 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5382 m))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3152) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6557 j D R z m T (ec60404_4710_1_5382 m) ec60404_4710_1_3152 (nat_lit 65536) (ec60404_4710_1_7564 j D R z m T)

private theorem ec60404_4710_1_7598 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_1371) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_1371 (ec60404_4710_1_5321 m) (ec60404_4710_1_6027 j D R z m) (ec60404_4710_1_7563 j D R z m T)

private theorem ec60404_4710_1_7599 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1371 (ec60404_4710_1_6027 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1371 (ec60404_4710_1_5321 m) (ec60404_4710_1_6027 j D R z m) (ec60404_4710_1_7563 j D R z m T)

private theorem ec60404_4710_1_7600 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5321 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_1371) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_1371 (ec60404_4710_1_5321 m) (ec60404_4710_1_6027 j D R z m) (ec60404_4710_1_7563 j D R z m T)

private theorem ec60404_4710_1_7603 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5666 j D R m T) ec60404_4710_1_3521 → @LE.le Real Real.instLE (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_5666 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3272 ec60404_4710_1_3521) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6580 j D R z m T (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_5666 j D R m T) ec60404_4710_1_3272 ec60404_4710_1_3521 (ec60404_4710_1_7579 j D R z m T)

private theorem ec60404_4710_1_7608 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1538 (ec60404_4710_1_6145 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1538 (ec60404_4710_1_5403 z m) (ec60404_4710_1_6145 j D R z m) (ec60404_4710_1_7578 j D R z m T)

private theorem ec60404_4710_1_7610 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5403 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1538) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1538 (ec60404_4710_1_5403 z m) (ec60404_4710_1_6145 j D R z m) (ec60404_4710_1_7578 j D R z m T)

private theorem ec60404_4710_1_7617 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_711 R) (ec60404_4710_1_5515 j D R m)) (Nat.add ec60404_4710_1_3466 ec60404_4710_1_3480) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6554 j D R z m T (ec60404_4710_1_711 R) (ec60404_4710_1_5515 j D R m) ec60404_4710_1_3466 ec60404_4710_1_3480 (ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2171 (ec60404_4710_1_711 R) (ec60404_4710_1_6476 j D R z m T) (ec60404_4710_1_7034 j D R z m T)) (ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2183 (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_6480 j D R z m T) (ec60404_4710_1_7021 j D R z m T))

private theorem ec60404_4710_1_7621 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5380 m) ec60404_4710_1_3895 → @LT.lt Real Real.instLT (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3179 ec60404_4710_1_3895) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6559 j D R z m T (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_3179 ec60404_4710_1_3895 (ec60404_4710_1_7595 j D R z m T)

private theorem ec60404_4710_1_7627 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5321 m))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3121) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6557 j D R z m T (ec60404_4710_1_5321 m) ec60404_4710_1_3121 (nat_lit 65536) (ec60404_4710_1_7600 j D R z m T)

private theorem ec60404_4710_1_7628 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_379 ec60404_4710_1_2693 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3132 ec60404_4710_1_2693) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6554 j D R z m T (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_3132 ec60404_4710_1_2693 (ec60404_4710_1_7598 j D R z m T)

private theorem ec60404_4710_1_7629 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_1333) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_1333 (ec60404_4710_1_5231 m) (ec60404_4710_1_5990 j D R z m) (ec60404_4710_1_7599 j D R z m T)

private theorem ec60404_4710_1_7630 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5231 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_1333) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_1333 (ec60404_4710_1_5231 m) (ec60404_4710_1_5990 j D R z m) (ec60404_4710_1_7599 j D R z m T)

private theorem ec60404_4710_1_7631 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1333 (ec60404_4710_1_5990 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1333 (ec60404_4710_1_5231 m) (ec60404_4710_1_5990 j D R z m) (ec60404_4710_1_7599 j D R z m T)

private theorem ec60404_4710_1_7636 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2109 ec60404_4710_1_1986) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6460 j D R z m T ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_2109 ec60404_4710_1_1986 (ec60404_4710_1_6454 j D R z m T ec60404_4710_1_1001 ec60404_4710_1_2097 (nat_lit 100) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_340 ec60404_4710_1_1001 (ec60404_4710_1_5194 D R) (ec60404_4710_1_7027 j D R z m T))) (ec60404_4710_1_6468 j D R z m T (nat_lit 70) (ec60404_4710_1_7047 j D R z m T))

private theorem ec60404_4710_1_7637 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2109 ec60404_4710_1_1986) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7636 j D R z m T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_4710_1_7639 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5403 z m))) (Nat.mul (nat_lit 256) ec60404_4710_1_3230) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_5403 z m) ec60404_4710_1_3230 (nat_lit 256) (ec60404_4710_1_7610 j D R z m T)

private theorem ec60404_4710_1_7646 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1495 (ec60404_4710_1_6086 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1495 (ec60404_4710_1_5475 z m) (ec60404_4710_1_6086 j D R z m) (ec60404_4710_1_7608 j D R z m T)

private theorem ec60404_4710_1_7652 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 1835007)) ec60404_4710_1_3069) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3069 Bool.true (nat_lit 1835007) (ec60404_4710_1_7637 j D R z m T)

private theorem ec60404_4710_1_7653 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5305 m) ec60404_4710_1_3889 → @LT.lt Real Real.instLT (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3160 ec60404_4710_1_3889) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6559 j D R z m T (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_3160 ec60404_4710_1_3889 (ec60404_4710_1_7627 j D R z m T)

private theorem ec60404_4710_1_7655 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5535 j D R m) (ec60404_4710_1_5328 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3635 ec60404_4710_1_3415) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T (ec60404_4710_1_5535 j D R m) (ec60404_4710_1_5328 m) ec60404_4710_1_3635 ec60404_4710_1_3415 (ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_5478 j D R m) ec60404_4710_1_3620 (nat_lit 32) (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2435 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6517 j D R z m T) (ec60404_4710_1_6927 j D R z m T))) (ec60404_4710_1_7228 j D R z m T)

private theorem ec60404_4710_1_7656 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_379 ec60404_4710_1_2693 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3097 ec60404_4710_1_2693) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6554 j D R z m T (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_3097 ec60404_4710_1_2693 (ec60404_4710_1_7629 j D R z m T)

private theorem ec60404_4710_1_7658 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4936 z)) ec60404_4710_1_3315 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (ec60404_4710_1_4936 z))) (Nat.add ec60404_4710_1_3092 ec60404_4710_1_3315) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6552 j D R z m T (ec60404_4710_1_5231 m) (ec60404_4710_1_4936 z) ec60404_4710_1_3092 ec60404_4710_1_3315 (ec60404_4710_1_7630 j D R z m T)

private theorem ec60404_4710_1_7664 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1286 (ec60404_4710_1_5952 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1286 (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5952 j D R z m) (ec60404_4710_1_7631 j D R z m T)

private theorem ec60404_4710_1_7665 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4362 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3116 ec60404_4710_1_4362) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3116 ec60404_4710_1_4362 Bool.true Bool.true (ec60404_4710_1_7652 j D R z m T)

private theorem ec60404_4710_1_7676 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5382 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1457) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1457 (ec60404_4710_1_5382 m) (ec60404_4710_1_6051 j D R z m) (ec60404_4710_1_7646 j D R z m T)

private theorem ec60404_4710_1_7678 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1457 (ec60404_4710_1_6051 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1457 (ec60404_4710_1_5382 m) (ec60404_4710_1_6051 j D R z m) (ec60404_4710_1_7646 j D R z m T)

private theorem ec60404_4710_1_7684 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4948 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_1246) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_1246 (ec60404_4710_1_4948 z) (ec60404_4710_1_5934 j D R z m) (ec60404_4710_1_7664 j D R z m T)

private theorem ec60404_4710_1_7685 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1246 (ec60404_4710_1_5934 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1246 (ec60404_4710_1_4948 z) (ec60404_4710_1_5934 j D R z m) (ec60404_4710_1_7664 j D R z m T)

private theorem ec60404_4710_1_7693 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5382 m))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3169) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_5382 m) ec60404_4710_1_3169 (nat_lit 65536) (ec60404_4710_1_7676 j D R z m T)

private theorem ec60404_4710_1_7694 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1389) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1389 (ec60404_4710_1_5321 m) (ec60404_4710_1_6025 j D R z m) (ec60404_4710_1_7678 j D R z m T)

private theorem ec60404_4710_1_7695 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1389 (ec60404_4710_1_6025 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1389 (ec60404_4710_1_5321 m) (ec60404_4710_1_6025 j D R z m) (ec60404_4710_1_7678 j D R z m T)

private theorem ec60404_4710_1_7696 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5321 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1389) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1389 (ec60404_4710_1_5321 m) (ec60404_4710_1_6025 j D R z m) (ec60404_4710_1_7678 j D R z m T)

private theorem ec60404_4710_1_7697 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2059 ec60404_4710_1_2140) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_2059 ec60404_4710_1_2140 Bool.true Bool.false (ec60404_4710_1_6461 j D R z m T ec60404_4710_1_1999 Bool.true (nat_lit 9353610478917778668388514589856756208286118395248639) (ec60404_4710_1_6460 j D R z m T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_1949 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6450 j D R z m T)) (ec60404_4710_1_7047 j D R z m T) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec60404_4710_1_6461 j D R z m T ec60404_4710_1_2089 Bool.false (nat_lit 26214399) (ec60404_4710_1_6458 j D R z m T ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_2046 (nat_lit 0) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_162 ec60404_4710_1_364 (ec60404_4710_1_5177 D R) (ec60404_4710_1_7033 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_6450 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))

private theorem ec60404_4710_1_7698 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4948 z))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3046) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6557 j D R z m T (ec60404_4710_1_4948 z) ec60404_4710_1_3046 (nat_lit 65536) (ec60404_4710_1_7684 j D R z m T)

private theorem ec60404_4710_1_7704 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1178 (ec60404_4710_1_5894 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1178 (ec60404_4710_1_4928 z) (ec60404_4710_1_5894 j D R z m) (ec60404_4710_1_7685 j D R z m T)

private theorem ec60404_4710_1_7705 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_1178) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_1178 (ec60404_4710_1_4928 z) (ec60404_4710_1_5894 j D R z m) (ec60404_4710_1_7685 j D R z m T)

private theorem ec60404_4710_1_7716 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_5347 m) (ec60404_4710_1_5354 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2187 ec60404_4710_1_3494) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6457 j D R z m T (ec60404_4710_1_5347 m) (ec60404_4710_1_5354 m) ec60404_4710_1_2187 ec60404_4710_1_3494 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_778 (ec60404_4710_1_5347 m) (ec60404_4710_1_5678 j D R m) (ec60404_4710_1_7014 j D R z m T)) (ec60404_4710_1_7175 j D R z m T)

private theorem ec60404_4710_1_7720 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5380 m) ec60404_4710_1_3913 → @LT.lt Real Real.instLT (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3202 ec60404_4710_1_3913) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_3202 ec60404_4710_1_3913 (ec60404_4710_1_7693 j D R z m T)

private theorem ec60404_4710_1_7723 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5321 m))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3148) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_5321 m) ec60404_4710_1_3148 (nat_lit 65536) (ec60404_4710_1_7696 j D R z m T)

private theorem ec60404_4710_1_7724 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_379 ec60404_4710_1_2716 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3141 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6583 j D R z m T (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_3141 ec60404_4710_1_2716 (ec60404_4710_1_7694 j D R z m T)

private theorem ec60404_4710_1_7726 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_4954 z) ec60404_4710_1_3865 → @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3077 ec60404_4710_1_3865) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6559 j D R z m T (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_3077 ec60404_4710_1_3865 (ec60404_4710_1_7698 j D R z m T)

private theorem ec60404_4710_1_7727 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5231 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1337) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1337 (ec60404_4710_1_5231 m) (ec60404_4710_1_5989 j D R z m) (ec60404_4710_1_7695 j D R z m T)

private theorem ec60404_4710_1_7728 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1337) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1337 (ec60404_4710_1_5231 m) (ec60404_4710_1_5989 j D R z m) (ec60404_4710_1_7695 j D R z m T)

private theorem ec60404_4710_1_7729 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1337 (ec60404_4710_1_5989 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1337 (ec60404_4710_1_5231 m) (ec60404_4710_1_5989 j D R z m) (ec60404_4710_1_7695 j D R z m T)

private theorem ec60404_4710_1_7732 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_379 ec60404_4710_1_2693 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2990 ec60404_4710_1_2693) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6554 j D R z m T (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_2990 ec60404_4710_1_2693 (ec60404_4710_1_7705 j D R z m T)

private theorem ec60404_4710_1_7736 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_5215 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_1108) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_1108 (ec60404_4710_1_5215 D R) (ec60404_4710_1_5866 j D R z m) (ec60404_4710_1_7704 j D R z m T)

private theorem ec60404_4710_1_7737 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1108 (ec60404_4710_1_5866 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1108 (ec60404_4710_1_5215 D R) (ec60404_4710_1_5866 j D R z m) (ec60404_4710_1_7704 j D R z m T)

private theorem ec60404_4710_1_7750 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5305 m) ec60404_4710_1_3909 → @LT.lt Real Real.instLT (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3177 ec60404_4710_1_3909) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_3177 ec60404_4710_1_3909 (ec60404_4710_1_7723 j D R z m T)

private theorem ec60404_4710_1_7755 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_5502 m) (ec60404_4710_1_5645 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3597 ec60404_4710_1_3237) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6556 j D R z m T (ec60404_4710_1_5502 m) (ec60404_4710_1_5645 j D R m T) ec60404_4710_1_3597 ec60404_4710_1_3237 (ec60404_4710_1_6547 j D R z m T ec60404_4710_1_2420 (ec60404_4710_1_5502 m) (ec60404_4710_1_6510 j D R z m T) (ec60404_4710_1_6875 j D R z m T)) (ec60404_4710_1_7459 j D R z m T)

private theorem ec60404_4710_1_7759 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_379 ec60404_4710_1_2716 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3134 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6583 j D R z m T (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_3134 ec60404_4710_1_2716 (ec60404_4710_1_7728 j D R z m T)

private theorem ec60404_4710_1_7760 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4936 z)) ec60404_4710_1_3326 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (ec60404_4710_1_4936 z))) (Nat.add ec60404_4710_1_3119 ec60404_4710_1_3326) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6581 j D R z m T (ec60404_4710_1_5231 m) (ec60404_4710_1_4936 z) ec60404_4710_1_3119 ec60404_4710_1_3326 (ec60404_4710_1_7727 j D R z m T)

private theorem ec60404_4710_1_7763 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1261 (ec60404_4710_1_5958 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1261 (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5958 j D R z m) (ec60404_4710_1_7729 j D R z m T)

private theorem ec60404_4710_1_7767 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1062 (ec60404_4710_1_5824 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1062 (ec60404_4710_1_111 z) (ec60404_4710_1_5824 j D R m) (ec60404_4710_1_7737 j D R z m T)

private theorem ec60404_4710_1_7788 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_1027 (ec60404_4710_1_5773 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_1027 (ec60404_4710_1_5229 j D R) (ec60404_4710_1_5773 j D R m) (ec60404_4710_1_7767 j D R z m T)

private theorem ec60404_4710_1_7791 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2543 ec60404_4710_1_3298) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6460 j D R z m T (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_2543 ec60404_4710_1_3298 (ec60404_4710_1_6454 j D R z m T (ec60404_4710_1_5382 m) ec60404_4710_1_2522 (nat_lit 65536) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1231 (ec60404_4710_1_5382 m) (ec60404_4710_1_6032 j D R z m) (ec60404_4710_1_6944 j D R z m T))) (ec60404_4710_1_7433 j D R z m T)

private theorem ec60404_4710_1_7796 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4948 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1236) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1236 (ec60404_4710_1_4948 z) (ec60404_4710_1_5935 j D R z m) (ec60404_4710_1_7763 j D R z m T)

private theorem ec60404_4710_1_7797 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1236 (ec60404_4710_1_5935 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1236 (ec60404_4710_1_4948 z) (ec60404_4710_1_5935 j D R z m) (ec60404_4710_1_7763 j D R z m T)

private theorem ec60404_4710_1_7802 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2543 ec60404_4710_1_3298) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_7791 j D R z m T (ec60404_4710_1_6071 j D R z m genericMarker)

private theorem ec60404_4710_1_7804 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2187 ec60404_4710_1_3494) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7716 j D R z m T (ec60404_4710_1_6745 m)

private theorem ec60404_4710_1_7815 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 1717986918399)) ec60404_4710_1_3919) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3919 Bool.true (nat_lit 1717986918399) (ec60404_4710_1_7802 j D R z m genericMarker T)

private theorem ec60404_4710_1_7819 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3924) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3924 Bool.false (nat_lit 26214399) (ec60404_4710_1_7804 j D R z m T)

private theorem ec60404_4710_1_7820 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5347 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_973) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_973 (ec60404_4710_1_5347 m) (ec60404_4710_1_5660 j D R m) (ec60404_4710_1_7788 j D R z m T)

private theorem ec60404_4710_1_7822 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_973 (ec60404_4710_1_5660 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_973 (ec60404_4710_1_5347 m) (ec60404_4710_1_5660 j D R m) (ec60404_4710_1_7788 j D R z m T)

private theorem ec60404_4710_1_7823 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4948 z))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3058) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_4948 z) ec60404_4710_1_3058 (nat_lit 65536) (ec60404_4710_1_7796 j D R z m T)

private theorem ec60404_4710_1_7826 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1167) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1167 (ec60404_4710_1_4928 z) (ec60404_4710_1_5898 j D R z m) (ec60404_4710_1_7797 j D R z m T)

private theorem ec60404_4710_1_7827 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1167 (ec60404_4710_1_5898 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1167 (ec60404_4710_1_4928 z) (ec60404_4710_1_5898 j D R z m) (ec60404_4710_1_7797 j D R z m T)

private theorem ec60404_4710_1_7829 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4098 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3928 ec60404_4710_1_4098) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3928 ec60404_4710_1_4098 Bool.true Bool.false (ec60404_4710_1_7815 j D R z m genericMarker T)

private theorem ec60404_4710_1_7834 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2532 ec60404_4710_1_3288) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6460 j D R z m T (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_2532 ec60404_4710_1_3288 (ec60404_4710_1_6454 j D R z m T (ec60404_4710_1_5321 m) ec60404_4710_1_2486 (nat_lit 65536) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1196 (ec60404_4710_1_5321 m) (ec60404_4710_1_5995 j D R z m) (ec60404_4710_1_6966 j D R z m T))) (ec60404_4710_1_7443 j D R z m T)

private theorem ec60404_4710_1_7835 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_3714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3937 ec60404_4710_1_3714) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3937 ec60404_4710_1_3714 Bool.false Bool.false (ec60404_4710_1_7819 j D R z m T)

private theorem ec60404_4710_1_7839 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2532 ec60404_4710_1_3288) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_7834 j D R z m T (ec60404_4710_1_6018 j D R z m genericMarker)

private theorem ec60404_4710_1_7848 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_925 (ec60404_4710_1_5590 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_925 (ec60404_4710_1_940 j) (ec60404_4710_1_5590 j D R m) (ec60404_4710_1_7822 j D R z m T)

private theorem ec60404_4710_1_7849 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_940 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_925) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_925 (ec60404_4710_1_940 j) (ec60404_4710_1_5590 j D R m) (ec60404_4710_1_7822 j D R z m T)

private theorem ec60404_4710_1_7850 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_940 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_925) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_925 (ec60404_4710_1_940 j) (ec60404_4710_1_5590 j D R m) (ec60404_4710_1_7822 j D R z m T)

private theorem ec60404_4710_1_7854 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_4954 z) ec60404_4710_1_3880 → @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3094 ec60404_4710_1_3880) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_3094 ec60404_4710_1_3880 (ec60404_4710_1_7823 j D R z m T)

private theorem ec60404_4710_1_7857 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_379 ec60404_4710_1_2716 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3040 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6583 j D R z m T (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_3040 ec60404_4710_1_2716 (ec60404_4710_1_7826 j D R z m T)

private theorem ec60404_4710_1_7858 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3896) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3896 Bool.true (nat_lit 26214399) (ec60404_4710_1_7839 j D R z m genericMarker T)

private theorem ec60404_4710_1_7859 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5215 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1115) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1115 (ec60404_4710_1_5215 D R) (ec60404_4710_1_5870 j D R z m) (ec60404_4710_1_7827 j D R z m T)

private theorem ec60404_4710_1_7861 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1115 (ec60404_4710_1_5870 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1115 (ec60404_4710_1_5215 D R) (ec60404_4710_1_5870 j D R z m) (ec60404_4710_1_7827 j D R z m T)

private theorem ec60404_4710_1_7864 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_711 R) (ec60404_4710_1_5515 j D R m)) (Nat.add ec60404_4710_1_3467 ec60404_4710_1_3479) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7141 j D R z m T (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2156 (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_6475 j D R z m T) (ec60404_4710_1_7052 j D R z m T))

private theorem ec60404_4710_1_7870 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4518 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3910 ec60404_4710_1_4518) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3910 ec60404_4710_1_4518 Bool.true Bool.true (ec60404_4710_1_7858 j D R z m genericMarker T)

private theorem ec60404_4710_1_7872 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5347 m)) ec60404_4710_1_2889 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m))) (Nat.add ec60404_4710_1_2879 ec60404_4710_1_2889) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6552 j D R z m T (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m) ec60404_4710_1_2879 ec60404_4710_1_2889 (ec60404_4710_1_7849 j D R z m T)

private theorem ec60404_4710_1_7873 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_822 (ec60404_4710_1_5196 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_822 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5196 D R) (ec60404_4710_1_7848 j D R z m T)

private theorem ec60404_4710_1_7875 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (ec60404_4710_1_5416 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_822) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_822 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5196 D R) (ec60404_4710_1_7848 j D R z m T)

private theorem ec60404_4710_1_7890 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_5502 m) (ec60404_4710_1_5645 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3632 ec60404_4710_1_3265) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6580 j D R z m T (ec60404_4710_1_5502 m) (ec60404_4710_1_5645 j D R m T) ec60404_4710_1_3632 ec60404_4710_1_3265 (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2485 (ec60404_4710_1_5502 m) (ec60404_4710_1_6524 j D R z m T) (ec60404_4710_1_6889 j D R z m T)) (ec60404_4710_1_7580 j D R z m T)

private theorem ec60404_4710_1_7894 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1083 (ec60404_4710_1_5828 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1083 (ec60404_4710_1_111 z) (ec60404_4710_1_5828 j D R m) (ec60404_4710_1_7861 j D R z m T)

private theorem ec60404_4710_1_7900 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_729 (ec60404_4710_1_5181 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_729 R (ec60404_4710_1_5181 D R) (ec60404_4710_1_7873 j D R z m T)

private theorem ec60404_4710_1_7902 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_729) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_729 R (ec60404_4710_1_5181 D R) (ec60404_4710_1_7873 j D R z m T)

private theorem ec60404_4710_1_7911 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_5552 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3475 ec60404_4710_1_4277) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6550 j D R z m T (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_5552 j D R m) ec60404_4710_1_3475 ec60404_4710_1_4277 (ec60404_4710_1_6547 j D R z m T ec60404_4710_1_2183 (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_6480 j D R z m T) (ec60404_4710_1_7021 j D R z m T)) (ec60404_4710_1_7325 j D R z m T)

private theorem ec60404_4710_1_7922 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3475 ec60404_4710_1_4277) Bool.false :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7911 j D R z m T (ec60404_4710_1_5910 j D hd R hr m)

private theorem ec60404_4710_1_7924 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1035 (ec60404_4710_1_5777 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1035 (ec60404_4710_1_5229 j D R) (ec60404_4710_1_5777 j D R m) (ec60404_4710_1_7894 j D R z m T)

private theorem ec60404_4710_1_7936 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_684 (ec60404_4710_1_5206 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_684 ec60404_4710_1_135 (ec60404_4710_1_5206 D R) (ec60404_4710_1_7900 j D R z m T)

private theorem ec60404_4710_1_7937 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_684) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_684 ec60404_4710_1_135 (ec60404_4710_1_5206 D R) (ec60404_4710_1_7900 j D R z m T)

private theorem ec60404_4710_1_7938 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5215 D R) ec60404_4710_1_2981 → @LE.le Real Real.instLE R (ec60404_4710_1_5215 D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_2818 ec60404_4710_1_2981) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6556 j D R z m T R (ec60404_4710_1_5215 D R) ec60404_4710_1_2818 ec60404_4710_1_2981 (ec60404_4710_1_7902 j D R z m T)

private theorem ec60404_4710_1_7941 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5214 T) (ec60404_4710_1_5593 j D R m)) (Nat.add ec60404_4710_1_3372 ec60404_4710_1_3394) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7195 j D R z m T (ec60404_4710_1_7089 j D R z m T)

private theorem ec60404_4710_1_7943 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_4502) Bool.false :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_4502 Bool.false (nat_lit 52428799) (ec60404_4710_1_7922 j D hd R hr z m T)

private theorem ec60404_4710_1_7948 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5347 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_982) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_982 (ec60404_4710_1_5347 m) (ec60404_4710_1_5675 j D R m) (ec60404_4710_1_7924 j D R z m T)

private theorem ec60404_4710_1_7949 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_982 (ec60404_4710_1_5675 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_982 (ec60404_4710_1_5347 m) (ec60404_4710_1_5675 j D R m) (ec60404_4710_1_7924 j D R z m T)

private theorem ec60404_4710_1_7955 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2384 ec60404_4710_1_3197) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6460 j D R z m T (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_2384 ec60404_4710_1_3197 (ec60404_4710_1_6454 j D R z m T (ec60404_4710_1_4948 z) ec60404_4710_1_2372 (nat_lit 65536) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1025 (ec60404_4710_1_4948 z) (ec60404_4710_1_5893 j D R z m) (ec60404_4710_1_6995 j D R z m T))) (ec60404_4710_1_7501 j D R z m T)

private theorem ec60404_4710_1_7956 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2384 ec60404_4710_1_3197) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_7955 j D R z m T (ec60404_4710_1_5319 j D R z genericMarker)

private theorem ec60404_4710_1_7958 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_488 (ec60404_4710_1_5207 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_488 ec60404_4710_1_130 (ec60404_4710_1_5207 D R) (ec60404_4710_1_7936 j D R z m T)

private theorem ec60404_4710_1_7971 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 7737125245533626718117887999)) ec60404_4710_1_3850) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3850 Bool.true (nat_lit 7737125245533626718117887999) (ec60404_4710_1_7956 j D R z genericMarker m T)

private theorem ec60404_4710_1_7973 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_922 (ec60404_4710_1_5575 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_922 (ec60404_4710_1_940 j) (ec60404_4710_1_5575 j D R m) (ec60404_4710_1_7949 j D R z m T)

private theorem ec60404_4710_1_7974 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_940 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_922) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_922 (ec60404_4710_1_940 j) (ec60404_4710_1_5575 j D R m) (ec60404_4710_1_7949 j D R z m T)

private theorem ec60404_4710_1_7980 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_297 (ec60404_4710_1_5179 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_297 ec60404_4710_1_1001 (ec60404_4710_1_5179 D R) (ec60404_4710_1_7958 j D R z m T)

private theorem ec60404_4710_1_7981 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_1001) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_297) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_297 ec60404_4710_1_1001 (ec60404_4710_1_5179 D R) (ec60404_4710_1_7958 j D R z m T)

private theorem ec60404_4710_1_7992 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2359 ec60404_4710_1_3184) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6460 j D R z m T (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) ec60404_4710_1_2359 ec60404_4710_1_3184 (ec60404_4710_1_6454 j D R z m T (ec60404_4710_1_4928 z) ec60404_4710_1_2321 (nat_lit 65536) (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_991 (ec60404_4710_1_4928 z) (ec60404_4710_1_5871 j D R z m) (ec60404_4710_1_7002 j D R z m T))) (ec60404_4710_1_7520 j D R z m T)

private theorem ec60404_4710_1_7993 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2359 ec60404_4710_1_3184) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7992 j D R z m T (ec60404_4710_1_4966 z)

private theorem ec60404_4710_1_8006 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2117 ec60404_4710_1_3233) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6458 j D R z m T (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) ec60404_4710_1_2117 ec60404_4710_1_3233 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_470 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5189 D R) (ec60404_4710_1_7024 j D R z m T)) (ec60404_4710_1_7462 j D R z m T)

private theorem ec60404_4710_1_8007 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5347 m)) ec60404_4710_1_2920 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m))) (Nat.add ec60404_4710_1_2892 ec60404_4710_1_2920) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6581 j D R z m T (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m) ec60404_4710_1_2892 ec60404_4710_1_2920 (ec60404_4710_1_7974 j D R z m T)

private theorem ec60404_4710_1_8008 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_825 (ec60404_4710_1_5200 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_825 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5200 D R) (ec60404_4710_1_7973 j D R z m T)

private theorem ec60404_4710_1_8009 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5416 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_825) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_825 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5200 D R) (ec60404_4710_1_7973 j D R z m T)

private theorem ec60404_4710_1_8013 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_4710_1_1001)) (Nat.mul (nat_lit 1) ec60404_4710_1_2741) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6562 j D R z m T (nat_lit 1) (ec60404_4710_1_7981 j D R z m T)

private theorem ec60404_4710_1_8017 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 ec60404_4710_1_149) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T ec60404_4710_1_149 ec60404_4710_1_364 (ec60404_4710_1_5208 D R) (ec60404_4710_1_7980 j D R z m T)

private theorem ec60404_4710_1_8018 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_149 (ec60404_4710_1_5208 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_149 ec60404_4710_1_364 (ec60404_4710_1_5208 D R) (ec60404_4710_1_7980 j D R z m T)

private theorem ec60404_4710_1_8019 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 118059162071741130342374)) ec60404_4710_1_3837) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3837 Bool.true (nat_lit 118059162071741130342374) (ec60404_4710_1_7993 j D R z m T)

private theorem ec60404_4710_1_8029 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_3860 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3847 ec60404_4710_1_3860) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3847 ec60404_4710_1_3860 Bool.true Bool.true (ec60404_4710_1_8019 j D R z m T)

private theorem ec60404_4710_1_8035 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_775) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_775 R (ec60404_4710_1_5174 D R) (ec60404_4710_1_8008 j D R z m T)

private theorem ec60404_4710_1_8037 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_775 (ec60404_4710_1_5174 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_775 R (ec60404_4710_1_5174 D R) (ec60404_4710_1_8008 j D R z m T)

private theorem ec60404_4710_1_8039 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_1086) ec60404_4710_1_2756 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_4710_1_364 ec60404_4710_1_1086)) (Nat.add ec60404_4710_1_2673 ec60404_4710_1_2756) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6552 j D R z m T ec60404_4710_1_364 ec60404_4710_1_1086 ec60404_4710_1_2673 ec60404_4710_1_2756 (ec60404_4710_1_8017 j D R z m T)

private theorem ec60404_4710_1_8040 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2608 ec60404_4710_1_4) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6546 j D R z m T ec60404_4710_1_4 ec60404_4710_1_232 (ec60404_4710_1_5184 D R) (ec60404_4710_1_8018 j D R z m T)

private theorem ec60404_4710_1_8041 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T) ec60404_4710_1_4 (ec60404_4710_1_5184 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6544 j D R z m T ec60404_4710_1_4 ec60404_4710_1_232 (ec60404_4710_1_5184 D R) (ec60404_4710_1_8018 j D R z m T)

private theorem ec60404_4710_1_8061 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_2117 ec60404_4710_1_3233) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8006 j D R z m T (ec60404_4710_1_6693 j hj m)

private theorem ec60404_4710_1_8068 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3723 ec60404_4710_1_3217) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3723 ec60404_4710_1_3217 Bool.false Bool.false (ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3713 Bool.false (nat_lit 26214399) (ec60404_4710_1_6462 j D R z m T (ec60404_4710_1_5361 m) (ec60404_4710_1_5395 m) ec60404_4710_1_2638 ec60404_4710_1_2651 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1456 (ec60404_4710_1_5361 m) (ec60404_4710_1_6235 j D R z m T) (ec60404_4710_1_6868 j D R z m T)) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_1506 (ec60404_4710_1_5395 m) (ec60404_4710_1_6249 j D R z m T) (ec60404_4710_1_6847 j D R z m T)) (ec60404_4710_1_5892 m))) (ec60404_4710_1_7545 j D R z m T)

private theorem ec60404_4710_1_8073 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_2659) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6563 j D R z m T (nat_lit 1048576) (ec60404_4710_1_8040 j D R z m T)

private theorem ec60404_4710_1_8077 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5204 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2608 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6547 j D R z m T (nat_lit 1) (ec60404_4710_1_5204 D R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573355494191607730342511608467286268922366779224288545986077901100)) (ec60404_4710_1_8041 j D R z m T)

private theorem ec60404_4710_1_8078 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_666) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_666 ec60404_4710_1_135 (ec60404_4710_1_5192 D R) (ec60404_4710_1_8037 j D R z m T)

private theorem ec60404_4710_1_8079 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_666 (ec60404_4710_1_5192 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_666 ec60404_4710_1_135 (ec60404_4710_1_5192 D R) (ec60404_4710_1_8037 j D R z m T)

private theorem ec60404_4710_1_8081 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5215 D R) ec60404_4710_1_2999 → @LE.le Real Real.instLE R (ec60404_4710_1_5215 D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2831 ec60404_4710_1_2999) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6580 j D R z m T R (ec60404_4710_1_5215 D R) ec60404_4710_1_2831 ec60404_4710_1_2999 (ec60404_4710_1_8035 j D R z m T)

private theorem ec60404_4710_1_8082 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3784) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3784 Bool.false (nat_lit 26214399) (ec60404_4710_1_8061 j D hj R z m T)

private theorem ec60404_4710_1_8107 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4157 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3807 ec60404_4710_1_4157) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3807 ec60404_4710_1_4157 Bool.false Bool.false (ec60404_4710_1_8082 j D hj R z m T)

private theorem ec60404_4710_1_8116 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_448 (ec60404_4710_1_5185 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_448 ec60404_4710_1_130 (ec60404_4710_1_5185 D R) (ec60404_4710_1_8079 j D R z m T)

private theorem ec60404_4710_1_8124 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_1015 j)) (Nat.add ec60404_4710_1_3290 ec60404_4710_1_3562) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7562 j D R z m T (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2278 (ec60404_4710_1_1015 j) (ec60404_4710_1_6498 j D R z m T) (ec60404_4710_1_7017 j D R z m T))

private theorem ec60404_4710_1_8129 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_5552 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3488 ec60404_4710_1_4296) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7071 j D R z m T (ec60404_4710_1_7399 j D R z m T)

private theorem ec60404_4710_1_8133 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3488 ec60404_4710_1_4296) Bool.false :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8129 j D R z m T (ec60404_4710_1_5910 j D hd R hr m)

private theorem ec60404_4710_1_8157 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_327 (ec60404_4710_1_5212 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_327 ec60404_4710_1_1001 (ec60404_4710_1_5212 D R) (ec60404_4710_1_8116 j D R z m T)

private theorem ec60404_4710_1_8165 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_4507) Bool.false :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4507 Bool.false (nat_lit 52428799) (ec60404_4710_1_8133 j D hd R hr z m T)

private theorem ec60404_4710_1_8179 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_181 (ec60404_4710_1_5203 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_181 ec60404_4710_1_364 (ec60404_4710_1_5203 D R) (ec60404_4710_1_8157 j D R z m T)

private theorem ec60404_4710_1_8180 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_181) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_181 ec60404_4710_1_364 (ec60404_4710_1_5203 D R) (ec60404_4710_1_8157 j D R z m T)

private theorem ec60404_4710_1_8196 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4487 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4512 ec60404_4710_1_4487) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4512 ec60404_4710_1_4487 Bool.false Bool.false (ec60404_4710_1_8165 j D hd R hr z m T)

private theorem ec60404_4710_1_8197 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R))) (Nat.add ec60404_4710_1_3657 ec60404_4710_1_2633) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6552 j D R z m T (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R) ec60404_4710_1_3657 ec60404_4710_1_2633 (ec60404_4710_1_6547 j D R z m T ec60404_4710_1_2576 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6535 j D R z m T) (ec60404_4710_1_6545 j D R z m T)) (ec60404_4710_1_8077 j D R z m T)

private theorem ec60404_4710_1_8205 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_37) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_37 ec60404_4710_1_232 (ec60404_4710_1_5176 D R) (ec60404_4710_1_8179 j D R z m T)

private theorem ec60404_4710_1_8215 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_5666 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3272 ec60404_4710_1_3521) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7603 j D R z m T (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2221 (ec60404_4710_1_5666 j D R m T) (ec60404_4710_1_6489 j D R z m T) (ec60404_4710_1_7030 j D R z m T))

private theorem ec60404_4710_1_8227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5528 j D R m) ec60404_4710_1_3647 → @Eq Real (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_5527 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4071 ec60404_4710_1_3647) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6555 j D R z m T (ec60404_4710_1_5527 j D R m) (ec60404_4710_1_5528 j D R m) ec60404_4710_1_4071 ec60404_4710_1_3647 (ec60404_4710_1_8197 j D R z m T)

private theorem ec60404_4710_1_8239 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_2674) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6592 j D R z m T (nat_lit 1048576) (ec60404_4710_1_8205 j D R z m T)

private theorem ec60404_4710_1_8250 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5214 T) (ec60404_4710_1_5593 j D R m)) (Nat.add ec60404_4710_1_3369 ec60404_4710_1_3390) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7350 j D R z m T (ec60404_4710_1_7285 j D R z m T)

private theorem ec60404_4710_1_8317 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_5527 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4071 ec60404_4710_1_3647) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8227 j D R z m T (ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2546 (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_6526 j D R z m T) (ec60404_4710_1_6732 j D R z m T))

private theorem ec60404_4710_1_8337 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (Nat.add ec60404_4710_1_4838 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_3190) ec60404_4710_1_3351)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) ec60404_4710_1_4838 s → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7255 j D R z m T (ec60404_4710_1_7517 j D R z m T)

private theorem ec60404_4710_1_8338 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (Nat.add ec60404_4710_1_4838 (Nat.mul (Nat.succ (nat_lit 204799)) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_3190) ec60404_4710_1_3351)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) ec60404_4710_1_4838 s → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8337 j D R z m T (nat_lit 204799)

private theorem ec60404_4710_1_8339 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) ec60404_4710_1_4838 s → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8338 j D R z m T (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_8340 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986077901100) ec60404_4710_1_2608 (ec60404_4710_1_6541 j D R z m T)) ec60404_4710_1_4838 Bool.true → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8339 j D R z m T Bool.true

private theorem ec60404_4710_1_8344 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_5598 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3400 ec60404_4710_1_4242) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7134 j D R z m T (ec60404_4710_1_7617 j D R z m T)

private theorem ec60404_4710_1_8361 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4071 ec60404_4710_1_3647) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8317 j D R z m T (ec60404_4710_1_6702 j D hj hd R hr m)

private theorem ec60404_4710_1_8374 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 23944442675199)) ec60404_4710_1_4467) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_4467 Bool.false (nat_lit 23944442675199) (ec60404_4710_1_8361 j D hj hd R hr z m T)

private theorem ec60404_4710_1_8382 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_231 j) (ec60404_4710_1_5613 j D R m T)) (Nat.add ec60404_4710_1_3259 ec60404_4710_1_3280) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7450 j D R z m T (ec60404_4710_1_7385 j D R z m T)

private theorem ec60404_4710_1_8448 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (ec60404_4710_1_4936 z))) (Nat.add ec60404_4710_1_3092 ec60404_4710_1_3315) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7658 j D R z m T (ec60404_4710_1_7305 j D R z m T)

private theorem ec60404_4710_1_8457 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5357 z m) ec60404_4710_1_3500 → @Eq Real (ec60404_4710_1_5357 z m) (ec60404_4710_1_5348 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4055 ec60404_4710_1_3500) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6555 j D R z m T (ec60404_4710_1_5348 z m) (ec60404_4710_1_5357 z m) ec60404_4710_1_4055 ec60404_4710_1_3500 (ec60404_4710_1_8448 j D R z m T)

private theorem ec60404_4710_1_8488 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (Nat.add ec60404_4710_1_4841 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_3230) ec60404_4710_1_3361)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_4841 s → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7404 j D R z m T (ec60404_4710_1_7639 j D R z m T)

private theorem ec60404_4710_1_8489 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (Nat.add ec60404_4710_1_4841 (Nat.mul (Nat.succ (nat_lit 204799)) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_3230) ec60404_4710_1_3361)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_4841 s → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8488 j D R z m T (nat_lit 204799)

private theorem ec60404_4710_1_8490 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_4841 s → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8489 j D R z m T (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_8491 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_4841 Bool.true → @LE.le Real Real.instLE (ec60404_4710_1_5360 m) (ec60404_4710_1_5462 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8490 j D R z m T Bool.true

private theorem ec60404_4710_1_8502 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3928 ec60404_4710_1_4098) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_7829 j D R z m genericMarker T (ec60404_4710_1_7197 j D R z m genericMarker T)

private theorem ec60404_4710_1_8521 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3624 ec60404_4710_1_4266) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_3624 ec60404_4710_1_4266 Bool.false Bool.false (ec60404_4710_1_6461 j D R z m T ec60404_4710_1_3599 Bool.false (nat_lit 26214399) (ec60404_4710_1_6458 j D R z m T (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_2848 ec60404_4710_1_2105 (ec60404_4710_1_6449 j D R z m T ec60404_4710_1_1795 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6423 j D R z m T) (ec60404_4710_1_6452 j D R z m T)) (ec60404_4710_1_6447 j D R z m T ec60404_4710_1_470 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5189 D R) (ec60404_4710_1_7024 j D R z m T)) (ec60404_4710_1_5696 j m))) (ec60404_4710_1_8068 j D R z m T)

private theorem ec60404_4710_1_8523 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3347 ec60404_4710_1_3135) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_7428 j D R z genericMarker m T (ec60404_4710_1_7697 j D R z m T)

private theorem ec60404_4710_1_8530 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4557 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_4511 ec60404_4710_1_4557) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_4511 ec60404_4710_1_4557 Bool.false Bool.true (ec60404_4710_1_8521 j D R z m T)

private theorem ec60404_4710_1_8531 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4506 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_4072 ec60404_4710_1_4506) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_4072 ec60404_4710_1_4506 Bool.true Bool.true (ec60404_4710_1_8523 j D R z genericMarker m T)

private theorem ec60404_4710_1_8532 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5666 j D R m T) (ec60404_4710_1_5659 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3518 ec60404_4710_1_4198) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6582 j D R z m T (ec60404_4710_1_5666 j D R m T) (ec60404_4710_1_5659 j D R m T) ec60404_4710_1_3518 ec60404_4710_1_4198 (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2221 (ec60404_4710_1_5666 j D R m T) (ec60404_4710_1_6489 j D R z m T) (ec60404_4710_1_7030 j D R z m T)) (ec60404_4710_1_8124 j D R z m T)

private theorem ec60404_4710_1_8533 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_1015 j) ec60404_4710_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3550 ec60404_4710_1_2721) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6580 j D R z m T (ec60404_4710_1_1015 j) ec60404_4710_1_364 ec60404_4710_1_3550 ec60404_4710_1_2721 (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2278 (ec60404_4710_1_1015 j) (ec60404_4710_1_6498 j D R z m T) (ec60404_4710_1_7017 j D R z m T)) (ec60404_4710_1_8180 j D R z m T)

private theorem ec60404_4710_1_8537 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5281 z m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3443 ec60404_4710_1_2693) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6554 j D R z m T (ec60404_4710_1_5281 z m) ec60404_4710_1_379 ec60404_4710_1_3443 ec60404_4710_1_2693 (ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2108 (ec60404_4710_1_5281 z m) (ec60404_4710_1_6469 j D R z m T) (ec60404_4710_1_7046 j D R z m T)) (ec60404_4710_1_8073 j D R z m T)

private theorem ec60404_4710_1_8543 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_5598 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3391 ec60404_4710_1_4240) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7308 j D R z m T (ec60404_4710_1_7864 j D R z m T)

private theorem ec60404_4710_1_8559 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (ec60404_4710_1_4936 z))) (Nat.add ec60404_4710_1_3119 ec60404_4710_1_3326) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7760 j D R z m T (ec60404_4710_1_7452 j D R z m T)

private theorem ec60404_4710_1_8560 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3116 ec60404_4710_1_4362) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_7665 j D R z m T (ec60404_4710_1_7582 j D R z m genericMarker T)

private theorem ec60404_4710_1_8561 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5461 m) ec60404_4710_1_135)) (Nat.add ec60404_4710_1_3336 ec60404_4710_1_2792) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7292 j D R z m T (ec60404_4710_1_7937 j D R z m T)

private theorem ec60404_4710_1_8567 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5357 z m) ec60404_4710_1_3492 → @Eq Real (ec60404_4710_1_5357 z m) (ec60404_4710_1_5348 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4059 ec60404_4710_1_3492) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_5348 z m) (ec60404_4710_1_5357 z m) ec60404_4710_1_4059 ec60404_4710_1_3492 (ec60404_4710_1_8559 j D R z m T)

private theorem ec60404_4710_1_8573 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5502 m) ec60404_4710_1_3600 → @Eq Real (ec60404_4710_1_5502 m) (ec60404_4710_1_5508 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3980 ec60404_4710_1_3600) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6555 j D R z m T (ec60404_4710_1_5508 m) (ec60404_4710_1_5502 m) ec60404_4710_1_3980 ec60404_4710_1_3600 (ec60404_4710_1_8561 j D R z m T)

private theorem ec60404_4710_1_8603 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_5648 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3282 ec60404_4710_1_4184) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7422 j D R z m T (ec60404_4710_1_7941 j D R z m T)

private theorem ec60404_4710_1_8621 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5281 z m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3434 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7208 j D R z m T (ec60404_4710_1_8239 j D R z m T)

private theorem ec60404_4710_1_8636 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5357 z m) (ec60404_4710_1_5348 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4055 ec60404_4710_1_3500) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8457 j D R z m T (ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2226 (ec60404_4710_1_5357 z m) (ec60404_4710_1_6486 j D R z m T) (ec60404_4710_1_7011 j D R z m T))

private theorem ec60404_4710_1_8639 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4055 ec60404_4710_1_3500) Bool.false :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8636 j D R z m T (ec60404_4710_1_6014 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8645 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5461 m) ec60404_4710_1_135)) (Nat.add ec60404_4710_1_3344 ec60404_4710_1_2819) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7439 j D R z m T (ec60404_4710_1_8078 j D R z m T)

private theorem ec60404_4710_1_8650 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 401721086761448243199)) ec60404_4710_1_4434) Bool.false :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_4434 Bool.false (nat_lit 401721086761448243199) (ec60404_4710_1_8639 j D R z genericMarker m genericMarker_1 T)

private theorem ec60404_4710_1_8654 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5502 m) ec60404_4710_1_3627 → @Eq Real (ec60404_4710_1_5502 m) (ec60404_4710_1_5508 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3985 ec60404_4710_1_3627) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_5508 m) (ec60404_4710_1_5502 m) ec60404_4710_1_3985 ec60404_4710_1_3627 (ec60404_4710_1_8645 j D R z m T)

private theorem ec60404_4710_1_8655 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5502 m) (ec60404_4710_1_5508 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3980 ec60404_4710_1_3600) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8573 j D R z m T (ec60404_4710_1_6546 j D R z m T ec60404_4710_1_2420 (ec60404_4710_1_5502 m) (ec60404_4710_1_6510 j D R z m T) (ec60404_4710_1_6875 j D R z m T))

private theorem ec60404_4710_1_8658 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3980 ec60404_4710_1_3600) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8655 j D R z m T (ec60404_4710_1_5905 m)

private theorem ec60404_4710_1_8661 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_4653 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4441 ec60404_4710_1_4653) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6560 j D R z m T ec60404_4710_1_4441 ec60404_4710_1_4653 Bool.false Bool.true (ec60404_4710_1_8650 j D R z genericMarker m genericMarker_1 T)

private theorem ec60404_4710_1_8662 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_4421) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_4421 Bool.false (nat_lit 52428799) (ec60404_4710_1_8658 j D R z m T)

private theorem ec60404_4710_1_8669 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_4222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4427 ec60404_4710_1_4222) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6560 j D R z m T ec60404_4710_1_4427 ec60404_4710_1_4222 Bool.false Bool.false (ec60404_4710_1_8662 j D R z m T)

private theorem ec60404_4710_1_8686 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE R (ec60404_4710_1_5215 D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_2818 ec60404_4710_1_2981) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7938 j D R z m T (ec60404_4710_1_7736 j D R z m T)

private theorem ec60404_4710_1_8687 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_2818 ec60404_4710_1_2981) Bool.false :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8686 j D R z m T (ec60404_4710_1_5263 D hd R hr)

private theorem ec60404_4710_1_8688 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3132 ec60404_4710_1_2693) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7628 j D R z m T (ec60404_4710_1_8073 j D R z m T)

private theorem ec60404_4710_1_8691 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_3890) Bool.false :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_3890 Bool.false (nat_lit 52428799) (ec60404_4710_1_8687 j D hd R hr z m T)

private theorem ec60404_4710_1_8693 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m))) (Nat.add ec60404_4710_1_2879 ec60404_4710_1_2889) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7872 j D R z m T (ec60404_4710_1_7820 j D R z m T)

private theorem ec60404_4710_1_8695 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3097 ec60404_4710_1_2693) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7656 j D R z m T (ec60404_4710_1_8073 j D R z m T)

private theorem ec60404_4710_1_8699 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5415 z m) (ec60404_4710_1_5349 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3525 ec60404_4710_1_3993) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6559 j D R z m T (ec60404_4710_1_5415 z m) (ec60404_4710_1_5349 z m) ec60404_4710_1_3525 ec60404_4710_1_3993 (ec60404_4710_1_6557 j D R z m T (ec60404_4710_1_5357 z m) ec60404_4710_1_3497 (nat_lit 65536) (ec60404_4710_1_6547 j D R z m T ec60404_4710_1_2226 (ec60404_4710_1_5357 z m) (ec60404_4710_1_6486 j D R z m T) (ec60404_4710_1_7011 j D R z m T))) (ec60404_4710_1_8537 j D R z m T)

private theorem ec60404_4710_1_8700 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3525 ec60404_4710_1_3993) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8699 j D R z m T (ec60404_4710_1_5736 z m)

private theorem ec60404_4710_1_8704 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_5416 j m) ec60404_4710_1_2841 → @Eq Real (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3882 ec60404_4710_1_2841) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6555 j D R z m T (ec60404_4710_1_5430 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_3882 ec60404_4710_1_2841 (ec60404_4710_1_8693 j D R z m T)

private theorem ec60404_4710_1_8706 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 6129777324851199)) ec60404_4710_1_4411) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_4411 Bool.true (nat_lit 6129777324851199) (ec60404_4710_1_8700 j D R z m T)

private theorem ec60404_4710_1_8713 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_5648 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3286 ec60404_4710_1_4181) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7567 j D R z m T (ec60404_4710_1_8250 j D R z m T)

private theorem ec60404_4710_1_8715 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_4410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4420 ec60404_4710_1_4410) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6560 j D R z m T ec60404_4710_1_4420 ec60404_4710_1_4410 Bool.true Bool.false (ec60404_4710_1_8706 j D R z m T)

private theorem ec60404_4710_1_8719 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2990 ec60404_4710_1_2693) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7732 j D R z m T (ec60404_4710_1_8073 j D R z m T)

private theorem ec60404_4710_1_8726 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5502 m) (ec60404_4710_1_5508 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3985 ec60404_4710_1_3627) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8654 j D R z m T (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2485 (ec60404_4710_1_5502 m) (ec60404_4710_1_6524 j D R z m T) (ec60404_4710_1_6889 j D R z m T))

private theorem ec60404_4710_1_8728 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3985 ec60404_4710_1_3627) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8726 j D R z m T (ec60404_4710_1_5905 m)

private theorem ec60404_4710_1_8739 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_4432) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4432 Bool.false (nat_lit 52428799) (ec60404_4710_1_8728 j D R z m T)

private theorem ec60404_4710_1_8748 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5357 z m) (ec60404_4710_1_5348 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4059 ec60404_4710_1_3492) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8567 j D R z m T (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2200 (ec60404_4710_1_5357 z m) (ec60404_4710_1_6484 j D R z m T) (ec60404_4710_1_7042 j D R z m T))

private theorem ec60404_4710_1_8751 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4059 ec60404_4710_1_3492) Bool.false :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8748 j D R z m T (ec60404_4710_1_6014 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8752 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4235 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4433 ec60404_4710_1_4235) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4433 ec60404_4710_1_4235 Bool.false Bool.false (ec60404_4710_1_8739 j D R z m T)

private theorem ec60404_4710_1_8753 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_5651 j D R m T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3242 ec60404_4710_1_4083) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7482 j D R z m T (ec60404_4710_1_8382 j D R z m T)

private theorem ec60404_4710_1_8758 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 401721086761448243199)) ec60404_4710_1_4439) Bool.false :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4439 Bool.false (nat_lit 401721086761448243199) (ec60404_4710_1_8751 j D R z genericMarker m genericMarker_1 T)

private theorem ec60404_4710_1_8764 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE R (ec60404_4710_1_5215 D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2831 ec60404_4710_1_2999) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8081 j D R z m T (ec60404_4710_1_7859 j D R z m T)

private theorem ec60404_4710_1_8765 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2831 ec60404_4710_1_2999) Bool.false :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8764 j D R z m T (ec60404_4710_1_5263 D hd R hr)

private theorem ec60404_4710_1_8768 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3141 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7724 j D R z m T (ec60404_4710_1_8239 j D R z m T)

private theorem ec60404_4710_1_8770 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4630 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4445 ec60404_4710_1_4630) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4445 ec60404_4710_1_4630 Bool.false Bool.true (ec60404_4710_1_8758 j D R z genericMarker m genericMarker_1 T)

private theorem ec60404_4710_1_8776 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_3906) Bool.false :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_3906 Bool.false (nat_lit 52428799) (ec60404_4710_1_8765 j D hd R hr z m T)

private theorem ec60404_4710_1_8777 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m))) (Nat.add ec60404_4710_1_2892 ec60404_4710_1_2920) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8007 j D R z m T (ec60404_4710_1_7948 j D R z m T)

private theorem ec60404_4710_1_8781 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3134 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7759 j D R z m T (ec60404_4710_1_8239 j D R z m T)

private theorem ec60404_4710_1_8789 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5416 j m) ec60404_4710_1_2878 → @Eq Real (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3899 ec60404_4710_1_2878) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_5430 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_3899 ec60404_4710_1_2878 (ec60404_4710_1_8777 j D R z m T)

private theorem ec60404_4710_1_8799 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3847 ec60404_4710_1_3860) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_8029 j D R z m T (ec60404_4710_1_7971 j D R z genericMarker m T)

private theorem ec60404_4710_1_8809 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_4710_1_364 ec60404_4710_1_1086)) (Nat.add ec60404_4710_1_2673 ec60404_4710_1_2756) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8039 j D R z m T (ec60404_4710_1_8013 j D R z m T)

private theorem ec60404_4710_1_8813 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3040 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7857 j D R z m T (ec60404_4710_1_8239 j D R z m T)

private theorem ec60404_4710_1_8818 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6548 j D R z m T) (ec60404_4710_1_940 j) ec60404_4710_1_2871 → @LT.lt Real Real.instLT ec60404_4710_1_1295 (ec60404_4710_1_940 j) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3770 ec60404_4710_1_2871) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6559 j D R z m T ec60404_4710_1_1295 (ec60404_4710_1_940 j) ec60404_4710_1_3770 ec60404_4710_1_2871 (ec60404_4710_1_8809 j D R z m T)

private theorem ec60404_4710_1_8829 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5415 z m) (ec60404_4710_1_5349 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3531 ec60404_4710_1_4003) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T (ec60404_4710_1_5415 z m) (ec60404_4710_1_5349 z m) ec60404_4710_1_3531 ec60404_4710_1_4003 (ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_5357 z m) ec60404_4710_1_3496 (nat_lit 65536) (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2200 (ec60404_4710_1_5357 z m) (ec60404_4710_1_6484 j D R z m T) (ec60404_4710_1_7042 j D R z m T))) (ec60404_4710_1_8621 j D R z m T)

private theorem ec60404_4710_1_8831 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3531 ec60404_4710_1_4003) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8829 j D R z m T (ec60404_4710_1_5736 z m)

private theorem ec60404_4710_1_8839 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 6129777324851199)) ec60404_4710_1_4414) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4414 Bool.true (nat_lit 6129777324851199) (ec60404_4710_1_8831 j D R z m T)

private theorem ec60404_4710_1_8843 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4422 ec60404_4710_1_4289) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4422 ec60404_4710_1_4289 Bool.true Bool.false (ec60404_4710_1_8839 j D R z m T)

private theorem ec60404_4710_1_8890 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3910 ec60404_4710_1_4518) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_7870 j D R z m genericMarker T (ec60404_4710_1_8502 j D R z m genericMarker T)

private theorem ec60404_4710_1_8893 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_4622 ec60404_4710_1_4633) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_4622 ec60404_4710_1_4633 Bool.true Bool.false (ec60404_4710_1_8890 j D R z m genericMarker T)

private theorem ec60404_4710_1_8939 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3179 ec60404_4710_1_3895) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7621 j D R z m T (ec60404_4710_1_8688 j D R z m T)

private theorem ec60404_4710_1_8941 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3179 ec60404_4710_1_3895) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8939 j D R z m T (ec60404_4710_1_6071 j D R z m genericMarker)

private theorem ec60404_4710_1_8946 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 26327193141998272066355199)) ec60404_4710_1_4335) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_4335 Bool.true (nat_lit 26327193141998272066355199) (ec60404_4710_1_8941 j D R z m genericMarker T)

private theorem ec60404_4710_1_8952 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3160 ec60404_4710_1_3889) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7653 j D R z m T (ec60404_4710_1_8695 j D R z m T)

private theorem ec60404_4710_1_8953 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3160 ec60404_4710_1_3889) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8952 j D R z m T (ec60404_4710_1_6018 j D R z m genericMarker)

private theorem ec60404_4710_1_8955 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_3449 ec60404_4710_1_4431) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_7352 j D R z m T (ec60404_4710_1_8799 j D R z genericMarker m T)

private theorem ec60404_4710_1_8963 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 401721086761448243199)) ec60404_4710_1_4328) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_4328 Bool.true (nat_lit 401721086761448243199) (ec60404_4710_1_8953 j D R z m genericMarker T)

private theorem ec60404_4710_1_8968 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_4344 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4333 ec60404_4710_1_4344) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6560 j D R z m T ec60404_4710_1_4333 ec60404_4710_1_4344 Bool.true Bool.true (ec60404_4710_1_8963 j D R z m genericMarker T)

private theorem ec60404_4710_1_8982 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3077 ec60404_4710_1_3865) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7726 j D R z m T (ec60404_4710_1_8719 j D R z m T)

private theorem ec60404_4710_1_8983 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3077 ec60404_4710_1_3865) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_8982 j D R z m T (ec60404_4710_1_5319 j D R z genericMarker)

private theorem ec60404_4710_1_8987 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 118567137224014495862617868690245283020799)) ec60404_4710_1_4300) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_4300 Bool.true (nat_lit 118567137224014495862617868690245283020799) (ec60404_4710_1_8983 j D R z genericMarker m T)

private theorem ec60404_4710_1_8990 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_4616 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4314 ec60404_4710_1_4616) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6560 j D R z m T ec60404_4710_1_4314 ec60404_4710_1_4616 Bool.true Bool.true (ec60404_4710_1_8987 j D R z genericMarker m T)

private theorem ec60404_4710_1_8992 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3882 ec60404_4710_1_2841) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8704 j D R z m T (ec60404_4710_1_7875 j D R z m T)

private theorem ec60404_4710_1_8998 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3882 ec60404_4710_1_2841) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8992 j D R z m T (ec60404_4710_1_6693 j hj m)

private theorem ec60404_4710_1_9001 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3202 ec60404_4710_1_3913) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7720 j D R z m T (ec60404_4710_1_8768 j D R z m T)

private theorem ec60404_4710_1_9002 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3202 ec60404_4710_1_3913) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_9001 j D R z m T (ec60404_4710_1_6071 j D R z m genericMarker)

private theorem ec60404_4710_1_9003 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ (nat_lit 23944442675199)) ec60404_4710_1_4272) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T ec60404_4710_1_4272 Bool.false (nat_lit 23944442675199) (ec60404_4710_1_8998 j D hj R z m T)

private theorem ec60404_4710_1_9005 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 26327193141998272066355199)) ec60404_4710_1_4352) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4352 Bool.true (nat_lit 26327193141998272066355199) (ec60404_4710_1_9002 j D R z m genericMarker T)

private theorem ec60404_4710_1_9006 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) ec60404_4710_1_4681 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4278 ec60404_4710_1_4681) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6560 j D R z m T ec60404_4710_1_4278 ec60404_4710_1_4681 Bool.false Bool.false (ec60404_4710_1_9003 j D hj R z m T)

private theorem ec60404_4710_1_9009 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3177 ec60404_4710_1_3909) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7750 j D R z m T (ec60404_4710_1_8781 j D R z m T)

private theorem ec60404_4710_1_9010 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3177 ec60404_4710_1_3909) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_9009 j D R z m T (ec60404_4710_1_6018 j D R z m genericMarker)

private theorem ec60404_4710_1_9014 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 401721086761448243199)) ec60404_4710_1_4341) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4341 Bool.true (nat_lit 401721086761448243199) (ec60404_4710_1_9010 j D R z m genericMarker T)

private theorem ec60404_4710_1_9017 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4358 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4349 ec60404_4710_1_4358) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4349 ec60404_4710_1_4358 Bool.true Bool.true (ec60404_4710_1_9014 j D R z m genericMarker T)

private theorem ec60404_4710_1_9026 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3094 ec60404_4710_1_3880) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7854 j D R z m T (ec60404_4710_1_8813 j D R z m T)

private theorem ec60404_4710_1_9027 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3094 ec60404_4710_1_3880) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_9026 j D R z m T (ec60404_4710_1_5319 j D R z genericMarker)

private theorem ec60404_4710_1_9028 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT ec60404_4710_1_1295 (ec60404_4710_1_940 j) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_3770 ec60404_4710_1_2871) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8818 j D R z m T (ec60404_4710_1_7850 j D R z m T)

private theorem ec60404_4710_1_9030 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_4072 ec60404_4710_1_4506) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8531 j D R z genericMarker m T (ec60404_4710_1_8560 j D R z m genericMarker_1 T)

private theorem ec60404_4710_1_9032 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 118567137224014495862617868690245283020799)) ec60404_4710_1_4320) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4320 Bool.true (nat_lit 118567137224014495862617868690245283020799) (ec60404_4710_1_9027 j D R z genericMarker m T)

private theorem ec60404_4710_1_9033 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4701 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_4635 ec60404_4710_1_4701) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_4635 ec60404_4710_1_4701 Bool.true Bool.true (ec60404_4710_1_9030 j D R z genericMarker m genericMarker_1 T)

private theorem ec60404_4710_1_9034 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4619 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4323 ec60404_4710_1_4619) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4323 ec60404_4710_1_4619 Bool.true Bool.true (ec60404_4710_1_9032 j D R z genericMarker m T)

private theorem ec60404_4710_1_9035 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3899 ec60404_4710_1_2878) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8789 j D R z m T (ec60404_4710_1_8009 j D R z m T)

private theorem ec60404_4710_1_9045 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3899 ec60404_4710_1_2878) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9035 j D R z m T (ec60404_4710_1_6693 j hj m)

private theorem ec60404_4710_1_9047 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 23944442675199)) ec60404_4710_1_4283) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4283 Bool.false (nat_lit 23944442675199) (ec60404_4710_1_9045 j D hj R z m T)

private theorem ec60404_4710_1_9149 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_4511 ec60404_4710_1_4557) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_8530 j D R z m T (ec60404_4710_1_8955 j D R z genericMarker m T)

private theorem ec60404_4710_1_9181 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4422 ec60404_4710_1_4289) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8843 j D R z m T (ec60404_4710_1_9047 j D hj R z m T)

private theorem ec60404_4710_1_9183 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4333 ec60404_4710_1_4344) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8968 j D R z m genericMarker T (ec60404_4710_1_8946 j D R z m genericMarker T)

private theorem ec60404_4710_1_9198 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4349 ec60404_4710_1_4358) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_9017 j D R z m genericMarker T (ec60404_4710_1_9005 j D R z m genericMarker T)

private theorem ec60404_4710_1_9236 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_4635 ec60404_4710_1_4701) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_9033 j D R z genericMarker m genericMarker_1 T (ec60404_4710_1_9149 j D R z genericMarker m T)

private theorem ec60404_4710_1_9237 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) ec60404_4710_1_4799 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add ec60404_4710_1_4771 ec60404_4710_1_4799) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T ec60404_4710_1_4771 ec60404_4710_1_4799 Bool.true Bool.true (ec60404_4710_1_9236 j D R z genericMarker m genericMarker_1 T)

private theorem ec60404_4710_1_9238 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4445 ec60404_4710_1_4630) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8770 j D R z genericMarker m genericMarker_1 T (ec60404_4710_1_9181 j D hj R z m T)

private theorem ec60404_4710_1_9240 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4712 ec60404_4710_1_4738) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4712 ec60404_4710_1_4738 Bool.true Bool.false (ec60404_4710_1_9238 j D hj R z genericMarker m genericMarker_1 T)

private theorem ec60404_4710_1_9249 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add ec60404_4710_1_4314 ec60404_4710_1_4616) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8990 j D R z genericMarker m T (ec60404_4710_1_9183 j D R z m genericMarker_1 T)

private theorem ec60404_4710_1_9259 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4323 ec60404_4710_1_4619) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_9034 j D R z genericMarker m T (ec60404_4710_1_9198 j D R z m genericMarker_1 T)

private theorem ec60404_4710_1_9326 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_3999 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_3970 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_3999 ec60404_4710_1_3970) (Bool.or Bool.true Bool.false) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6124 z m

private theorem ec60404_4710_1_9327 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_1349 ec60404_4710_1_2228) (Bool.or Bool.true Bool.true) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6997 z m

private theorem ec60404_4710_1_9328 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_3345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.mul (Nat.succ (nat_lit 9)) ec60404_4710_1_3345) Bool.false :=
  fun (z m : Nat) ↦ ec60404_4710_1_6122 z m

private theorem ec60404_4710_1_9329 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_2464 ec60404_4710_1_3528) (Bool.or Bool.false Bool.false) :=
  fun (z m : Nat) ↦ ec60404_4710_1_7051 z m

private theorem ec60404_4710_1_9330 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_3363 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_2829 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_3363 ec60404_4710_1_2829) (Bool.or Bool.false Bool.true) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6128 z m

private theorem ec60404_4710_1_9331 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_4510 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) ec60404_4710_1_4628 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_4510 ec60404_4710_1_4628) (Bool.or Bool.true Bool.true) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6123 z m

private theorem ec60404_4710_1_9332 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (ec60404_4710_1_6080 z m)) (Nat.add ec60404_4710_1_4510 ec60404_4710_1_4628) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032784585166990869320) ec60404_4710_1_1186 (Nat.add ec60404_4710_1_4510 ec60404_4710_1_4628)) Bool.true → False :=
  fun (z m : Nat) ↦ ec60404_4710_1_6118 z m

private theorem ec60404_4710_1_9333 :
    ∀ (z m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5417 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5460 z m) ec60404_4710_1_1079) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6100 z m) (Nat.add ec60404_4710_1_1800 ec60404_4710_1_2631) Bool.false :=
  fun (z m : Nat) ↦ ec60404_4710_1_6835 z m

private theorem ec60404_4710_1_9339 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5640 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 ec60404_4710_1_79) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_6491 j D R m T

private theorem ec60404_4710_1_9340 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5963 j D R m T

private theorem ec60404_4710_1_9341 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) T → @LE.le Real Real.instLE (ec60404_4710_1_5513 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE T (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5513 j D R m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE T (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5513 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) T → @LE.le Real Real.instLE T (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5513 j D R m) → @LE.le Real Real.instLE (ec60404_4710_1_5513 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false T) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5513 j D R m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false T) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5513 j D R m))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5644 j D R m T

private theorem ec60404_4710_1_9343 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) (Nat.add ec60404_4710_1_718 ec60404_4710_1_1029) Bool.false :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_6806 j D R m T

private theorem ec60404_4710_1_9345 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE (ec60404_4710_1_5584 j D R m T) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5584 j D R m T) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5584 j D R m T) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5584 j D R m T) → @LE.le Real Real.instLE (ec60404_4710_1_5584 j D R m T) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5584 j D R m T)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5584 j D R m T))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5657 j D R m T

private theorem ec60404_4710_1_9347 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5949 j D R m T)) (ec60404_4710_1_5621 j D R m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 ec60404_4710_1_148) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_6370 j D R m T

private theorem ec60404_4710_1_9348 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5957 j D R m T) (Nat.add ec60404_4710_1_500 (nat_lit 0)) Bool.false :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_6679 j D R m T

private theorem ec60404_4710_1_9351 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1883 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6449 j D R z m T

private theorem ec60404_4710_1_9352 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6551 j D R z m T

private theorem ec60404_4710_1_9353 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6456 j D R z m T

private theorem ec60404_4710_1_9354 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6461 j D R z m T

private theorem ec60404_4710_1_9355 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T

private theorem ec60404_4710_1_9356 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1883 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6447 j D R z m T

private theorem ec60404_4710_1_9357 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T

private theorem ec60404_4710_1_9359 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6560 j D R z m T

private theorem ec60404_4710_1_9360 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5360 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5403 z m))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec60404_4710_1_5403 z m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6681 j D R z m genericMarker

private theorem ec60404_4710_1_9361 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1658 (ec60404_4710_1_6408 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6796 j D R z m T

private theorem ec60404_4710_1_9363 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @LE.le Real Real.instLE (ec60404_4710_1_5448 m) (ec60404_4710_1_9344 j D R m T) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec60404_4710_1_9344 j D R m T) (ec60404_4710_1_5448 m) h

private theorem ec60404_4710_1_9364 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5446 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_9344 j D R m T)) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ ec60404_4710_1_5500 m (ec60404_4710_1_9344 j D R m T) (ec60404_4710_1_9363 j D R m T h) (ec60404_4710_1_6688 m)

private theorem ec60404_4710_1_9365 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_9344 j D R m T) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ ec60404_4710_1_5499 m (ec60404_4710_1_9344 j D R m T) (ec60404_4710_1_6688 m) (ec60404_4710_1_9363 j D R m T h)

private theorem ec60404_4710_1_9366 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (ec60404_4710_1_5584 j D R m T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5584 j D R m T))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ (ec60404_4710_1_9345 j D R m T).2.2.2.2.2.1 (ec60404_4710_1_9365 j D R m T h)

private theorem ec60404_4710_1_9367 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_9350 j D R m T) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_9350 j D R m T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_9350 j D R m T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec60404_4710_1_9344 j D R m T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec60404_4710_1_9345 j D R m T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules j).1) (ec60404_4710_1_9365 j D R m T h))

private theorem ec60404_4710_1_9368 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) T (ec60404_4710_1_5513 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false T) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5513 j D R m))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ (ec60404_4710_1_9341 j D R m T).2.2.2.2.2.1 (ec60404_4710_1_9367 j D R m T h)

private theorem ec60404_4710_1_9369 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_9344 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_9337 j D R m T)) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ ec60404_4710_1_234 (ec60404_4710_1_9344 j D R m T) (ec60404_4710_1_9337 j D R m T) (ec60404_4710_1_9365 j D R m T h) (ec60404_4710_1_412 (ec60404_4710_1_9349 j D R m T) (Nat.add ec60404_4710_1_1367 ec60404_4710_1_686) (ec60404_4710_1_9344 j D R m T) (ec60404_4710_1_9337 j D R m T) ec60404_4710_1_772 ec60404_4710_1_619 (ec60404_4710_1_9347 j D R m T) (ec60404_4710_1_9339 j D R m T) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec60404_4710_1_9340 j D R m T ec60404_4710_1_1367 ec60404_4710_1_686 Bool.false Bool.false (ec60404_4710_1_9343 j D R m T) (ec60404_4710_1_9348 j D R m T)))

private theorem ec60404_4710_1_9370 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_528 R) (ec60404_4710_1_5480 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_528 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5480 j D R m))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_528 R) (ec60404_4710_1_5480 j D R m)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_9335 j D R m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_9335 j D R m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec60404_4710_1_9350 j D R m T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec60404_4710_1_9341 j D R m T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero T (ec60404_4710_1_5234 T hT))) (ec60404_4710_1_9367 j D R m T h)))

private theorem ec60404_4710_1_9371 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_9350 j D R m T) (ec60404_4710_1_988 j))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_9350 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_988 j))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_9350 j D R m T) (ec60404_4710_1_988 j)).2.2.2.2.2.2.2.2.2.2.1 (ec60404_4710_1_422 (ec60404_4710_1_9349 j D R m T) (Nat.add ec60404_4710_1_686 ec60404_4710_1_1841) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_9337 j D R m T) (nat_lit 0) ec60404_4710_1_619 (ec60404_4710_1_5962 j D R m T) (ec60404_4710_1_9339 j D R m T) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_9340 j D R m T ec60404_4710_1_686 ec60404_4710_1_1841 Bool.false Bool.true (ec60404_4710_1_9348 j D R m T) (ec60404_4710_1_9340 j D R m T ec60404_4710_1_855 ec60404_4710_1_1367 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_9342 j D R m T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_9344 j D R m T) (nat_lit 0) ec60404_4710_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_9342 j D R m T)) (ec60404_4710_1_9347 j D R m T) (ec60404_4710_1_9365 j D R m T h)) (ec60404_4710_1_9343 j D R m T))))

private theorem ec60404_4710_1_9376 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_9344 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_9337 j D R m T)) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ ec60404_4710_1_9369 j D R m T h

private theorem ec60404_4710_1_9377 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9357 j D R z m T

private theorem ec60404_4710_1_9378 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1883 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9356 j D R z m T

private theorem ec60404_4710_1_9379 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (T : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_9350 j D R m T) (ec60404_4710_1_988 j))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_9350 j D R m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_988 j))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ ec60404_4710_1_9371 j D R m T h

private theorem ec60404_4710_1_9380 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1658 (ec60404_4710_1_6408 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9361 j D R z m T

private theorem ec60404_4710_1_9381 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9355 j D R z m T

private theorem ec60404_4710_1_9383 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9354 j D R z m T

private theorem ec60404_4710_1_9384 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9353 j D R z m T

private theorem ec60404_4710_1_9385 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1883 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9351 j D R z m T

private theorem ec60404_4710_1_9386 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_988 j) ec60404_4710_1_232 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_988 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_988 j) ec60404_4710_1_232) ↦ ec60404_4710_1_234 (ec60404_4710_1_988 j) ec60404_4710_1_232 (ec60404_4710_1_1040 j hj) h

private theorem ec60404_4710_1_9390 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1883 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9378 j D R z m T

private theorem ec60404_4710_1_9391 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1883 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9385 j D R z m T

private theorem ec60404_4710_1_9392 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9383 j D R z m T

private theorem ec60404_4710_1_9393 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) ec60404_4710_1_1658 (ec60404_4710_1_6408 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9380 j D R z m T

private theorem ec60404_4710_1_9395 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6450 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9384 j D R z m T

private theorem ec60404_4710_1_9396 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9381 j D R z m T

private theorem ec60404_4710_1_9397 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9377 j D R z m T

private theorem ec60404_4710_1_9398 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9352 j D R z m T

private theorem ec60404_4710_1_9399 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9359 j D R z m T

private theorem ec60404_4710_1_9400 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9399 j D R z m T

private theorem ec60404_4710_1_9401 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6548 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9398 j D R z m T

private theorem ec60404_4710_1_9402 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) → False :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec60404_4710_1_988 j) ec60404_4710_1_232 (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_988 j) ec60404_4710_1_232) ↦ ec60404_4710_1_5669 j D R m (fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_5328 m) (ec60404_4710_1_9372 j D R m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 37414441915671114708034680810623805595347451268300900) ec60404_4710_1_1883 (ec60404_4710_1_6433 j D R z m T) (Nat.add ec60404_4710_1_4771 ec60404_4710_1_4799) (ec60404_4710_1_9237 j D R z genericMarker m genericMarker_1 T (ec60404_4710_1_9395 j D R z m T ec60404_4710_1_4744 ec60404_4710_1_4743 Bool.true Bool.true (ec60404_4710_1_8893 j D R z m genericMarker_1 T (ec60404_4710_1_9395 j D R z m T ec60404_4710_1_4058 ec60404_4710_1_4508 Bool.false Bool.false (ec60404_4710_1_9392 j D R z m T ec60404_4710_1_4041 Bool.false (nat_lit 26214399) (ec60404_4710_1_7341 j D R z m T (ec60404_4710_1_9366 j D R m T h))) (ec60404_4710_1_8107 j D hj R z m T (ec60404_4710_1_9392 j D R z m T ec60404_4710_1_4138 Bool.false (nat_lit 26214399) (ec60404_4710_1_6458 j D R z m T (ec60404_4710_1_9389 j D R m T) (ec60404_4710_1_5659 j D R m T) ec60404_4710_1_2724 ec60404_4710_1_3732 (ec60404_4710_1_9391 j D R z m T ec60404_4710_1_1573 (ec60404_4710_1_9389 j D R m T) (ec60404_4710_1_9394 j D R z m T) (ec60404_4710_1_9393 j D R z m T)) (ec60404_4710_1_6463 j D R z m T (ec60404_4710_1_9388 j D R m T) (ec60404_4710_1_1015 j) ec60404_4710_1_2614 ec60404_4710_1_2754 (ec60404_4710_1_9390 j D R z m T ec60404_4710_1_1401 (ec60404_4710_1_9388 j D R m T) (ec60404_4710_1_6176 j D R z m T) (ec60404_4710_1_6892 j D R z m T)) (ec60404_4710_1_9390 j D R z m T ec60404_4710_1_1658 (ec60404_4710_1_1015 j) (ec60404_4710_1_6408 j D R z m T) (ec60404_4710_1_6769 j D R z m T))) (ec60404_4710_1_9379 j D R m T h)))))) (ec60404_4710_1_8848_q847 j D hj hd R hr z genericMarker m T (ec60404_4710_1_9395 j D R z m T ec60404_4710_1_4425 ec60404_4710_1_4437 Bool.false Bool.false (ec60404_4710_1_7835 j D R z m T (ec60404_4710_1_9392 j D R z m T ec60404_4710_1_3704 Bool.false (nat_lit 26214399) (ec60404_4710_1_6457 j D R z m T (ec60404_4710_1_9387 j D R m T) (ec60404_4710_1_9389 j D R m T) ec60404_4710_1_2547 ec60404_4710_1_2742 (ec60404_4710_1_9391 j D R z m T ec60404_4710_1_1294 (ec60404_4710_1_9387 j D R m T) (ec60404_4710_1_6068 j D R z m) (ec60404_4710_1_6929 j D R z m T)) (ec60404_4710_1_9390 j D R z m T ec60404_4710_1_1573 (ec60404_4710_1_9389 j D R m T) (ec60404_4710_1_9394 j D R z m T) (ec60404_4710_1_9393 j D R z m T)) (ec60404_4710_1_9376 j D R m T h)))) (ec60404_4710_1_9395 j D R z m T ec60404_4710_1_3541 ec60404_4710_1_4048 Bool.false Bool.false (ec60404_4710_1_9392 j D R z m T ec60404_4710_1_3508 Bool.false (nat_lit 26214399) (ec60404_4710_1_7082 j D R z m T (ec60404_4710_1_9386 j hj h_1))) (ec60404_4710_1_9392 j D R z m T ec60404_4710_1_4033 Bool.false (nat_lit 26214399) (ec60404_4710_1_7321 j D R z m T (ec60404_4710_1_5638 j D R m (ec60404_4710_1_6023 j D R z m genericMarker_1) h_2)))))))) (@Eq.refl Bool Bool.true)) fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec60404_4710_1_9372 j D R m) (ec60404_4710_1_5328 m)) ↦ ec60404_4710_1_9332 z m (ec60404_4710_1_9331 z m (ec60404_4710_1_9326 z m (ec60404_4710_1_9330 z m (ec60404_4710_1_9328 z m (ec60404_4710_1_9333 z m (ec60404_4710_1_9360 j D R z m genericMarker_1 (ec60404_4710_1_8491 j D R z m T (ec60404_4710_1_9323_q847 j D R z genericMarker m genericMarker_1 T hT hT' (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4817 ec60404_4710_1_4812 Bool.true Bool.true (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4770 ec60404_4710_1_4793 Bool.true Bool.true (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4625 ec60404_4710_1_4699 Bool.false Bool.true (ec60404_4710_1_8752 j D R z m T (ec60404_4710_1_9397 j D R z m T ec60404_4710_1_4228 Bool.false (nat_lit 52428799) (ec60404_4710_1_7890 j D R z m T (ec60404_4710_1_9364 j D R m T h)))) (ec60404_4710_1_9259 j D R z genericMarker m genericMarker_1 T)) (ec60404_4710_1_9240 j D hj R z genericMarker m genericMarker_1 T (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4458 ec60404_4710_1_4688 Bool.false Bool.false (ec60404_4710_1_9397 j D R z m T ec60404_4710_1_4451 Bool.false (nat_lit 52428799) (ec60404_4710_1_8713 j D R z m T (ec60404_4710_1_9368 j D R m T h))) (ec60404_4710_1_8196 j D hd R hr z m T (ec60404_4710_1_9397 j D R z m T ec60404_4710_1_4483 Bool.false (nat_lit 52428799) (ec60404_4710_1_8532 j D R z m T (ec60404_4710_1_9379 j D R m T h))))))) (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4783 ec60404_4710_1_4763 Bool.true Bool.true (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4737 ec60404_4710_1_4655 Bool.true Bool.true (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4489 ec60404_4710_1_4678 Bool.false Bool.true (ec60404_4710_1_9397 j D R z m T ec60404_4710_1_4482 Bool.false (nat_lit 52428799) (ec60404_4710_1_8543 j D R z m T (ec60404_4710_1_9370 j D R m T hT h))) (ec60404_4710_1_9023_q847 j D hj hd R hr z m T)) (ec60404_4710_1_9260_q847 j D hj hd R hr z genericMarker m T)) (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4682 ec60404_4710_1_4649 Bool.true Bool.true (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4192 ec60404_4710_1_4585 Bool.false Bool.true (ec60404_4710_1_9397 j D R z m T ec60404_4710_1_4180 Bool.false (nat_lit 52428799) (ec60404_4710_1_8215 j D R z m T (ec60404_4710_1_9376 j D R m T h))) (ec60404_4710_1_8933_q847 j D R z genericMarker m genericMarker_1 T)) (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4049 ec60404_4710_1_4543 Bool.false Bool.true (ec60404_4710_1_9397 j D R z m T ec60404_4710_1_4036 Bool.false (nat_lit 52428799) (ec60404_4710_1_8533 j D R z m T (ec60404_4710_1_9386 j hj h_1))) (ec60404_4710_1_9396 j D R z m T ec60404_4710_1_4281 ec60404_4710_1_3922 Bool.true Bool.false (ec60404_4710_1_9397 j D R z m T ec60404_4710_1_4276 Bool.true (nat_lit 13055999) (ec60404_4710_1_7655 j D R z m T h_2)) (ec60404_4710_1_8776 j D hd R hr z m T))))))))))) (ec60404_4710_1_9327 z m)) (ec60404_4710_1_9329 z m)) (ec60404_4710_1_9362_q847 j D R z genericMarker m genericMarker_1)) (@Eq.refl Bool Bool.true)) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec60404_4710_1_232 (ec60404_4710_1_988 j)) ↦ ec60404_4710_1_9254_q847 j D hj hd R hr z genericMarker m genericMarker_1 fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec60404_4710_1_9334 j D R m) (ec60404_4710_1_5328 m)) ↦ ec60404_4710_1_9332 z m (ec60404_4710_1_9331 z m (ec60404_4710_1_9326 z m (ec60404_4710_1_9330 z m (ec60404_4710_1_9328 z m (ec60404_4710_1_9333 z m (ec60404_4710_1_9360 j D R z m genericMarker_1 (ec60404_4710_1_8340 j D R z m T (ec60404_4710_1_9319_q847 j D R z genericMarker m genericMarker_1 T hT hT' (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4816 ec60404_4710_1_4808 Bool.true Bool.true (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4767 ec60404_4710_1_4789 Bool.true Bool.true (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4620 ec60404_4710_1_4698 Bool.false Bool.true (ec60404_4710_1_8669 j D R z m T (ec60404_4710_1_9401 j D R z m T ec60404_4710_1_4207 Bool.false (nat_lit 52428799) (ec60404_4710_1_7755 j D R z m T (ec60404_4710_1_9364 j D R m T h)))) (ec60404_4710_1_9249 j D R z genericMarker m genericMarker_1 T)) (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4722 ec60404_4710_1_4720 Bool.true Bool.false (ec60404_4710_1_8661 j D R z genericMarker m genericMarker_1 T (ec60404_4710_1_8715 j D R z m T (ec60404_4710_1_9401 j D R z m T ec60404_4710_1_4409 Bool.false (nat_lit 52428799) (ec60404_4710_1_8753 j D R z m T (ec60404_4710_1_9366 j D R m T h))))) (ec60404_4710_1_9006 j D hj R z m T (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4456 ec60404_4710_1_4504 Bool.false Bool.false (ec60404_4710_1_9401 j D R z m T ec60404_4710_1_4449 Bool.false (nat_lit 52428799) (ec60404_4710_1_8603 j D R z m T (ec60404_4710_1_9368 j D R m T h))) (ec60404_4710_1_7943 j D hd R hr z m T))))) (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4773 ec60404_4710_1_4761 Bool.true Bool.true (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4679 ec60404_4710_1_4686 Bool.false Bool.true (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4490 ec60404_4710_1_4469 Bool.false Bool.false (ec60404_4710_1_9401 j D R z m T ec60404_4710_1_4485 Bool.false (nat_lit 52428799) (ec60404_4710_1_8344 j D R z m T (ec60404_4710_1_9370 j D R m T hT h))) (ec60404_4710_1_8374 j D hj hd R hr z m T)) (ec60404_4710_1_9225_q847 j D hj hd R hr z genericMarker m T)) (ec60404_4710_1_9142_q847 j D hj R z genericMarker m genericMarker_1 T (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4217 ec60404_4710_1_4536 Bool.true Bool.true (ec60404_4710_1_9401 j D R z m T ec60404_4710_1_4212 Bool.true (nat_lit 23944390246399) (ec60404_4710_1_9028 j D R z m T (ec60404_4710_1_715 (ec60404_4710_1_880 j) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_2061 j) ec60404_4710_1_2844 ec60404_4710_1_403 (ec60404_4710_1_880 j) ec60404_4710_1_720 ec60404_4710_1_779 (ec60404_4710_1_4560 j) (ec60404_4710_1_4416 j) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_3650 j Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_2271 j) ec60404_4710_1_232 (ec60404_4710_1_133 j) ec60404_4710_1_661 ec60404_4710_1_817 (ec60404_4710_1_4509 j) (ec60404_4710_1_4236 j) (ec60404_4710_1_663 (ec60404_4710_1_2110 j) (ec60404_4710_1_878 ec60404_4710_1_2394) ec60404_4710_1_232 (ec60404_4710_1_133 j) ec60404_4710_1_678 ec60404_4710_1_856 (ec60404_4710_1_2343 j (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_4412 j)) (ec60404_4710_1_2344 j ec60404_4710_1_219 (ec60404_4710_1_133 j) ec60404_4710_1_1094 (ec60404_4710_1_3852 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2373 j ec60404_4710_1_814 ec60404_4710_1_2394 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_2341 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_2341 j)) (ec60404_4710_1_2343 j ec60404_4710_1_84 ec60404_4710_1_365 ec60404_4710_1_640 (ec60404_4710_1_4254 j)) ec60404_4710_1_1329) (ec60404_4710_1_2373 j ec60404_4710_1_1239 ec60404_4710_1_1688 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_2341 j) ec60404_4710_1_232 (ec60404_4710_1_988 j) ec60404_4710_1_690 ec60404_4710_1_914 (ec60404_4710_1_2344 j (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_4412 j)) (ec60404_4710_1_2343 j ec60404_4710_1_343 (ec60404_4710_1_988 j) (ec60404_4710_1_1398 j) (ec60404_4710_1_2347 j)) h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_2341 j) (ec60404_4710_1_988 j) (ec60404_4710_1_807 j) ec60404_4710_1_935 ec60404_4710_1_1214 (ec60404_4710_1_2344 j ec60404_4710_1_343 (ec60404_4710_1_988 j) (ec60404_4710_1_1398 j) (ec60404_4710_1_2347 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_2341 j) (ec60404_4710_1_133 j) ec60404_4710_1_501 ec60404_4710_1_848 ec60404_4710_1_787 (ec60404_4710_1_2343 j ec60404_4710_1_219 (ec60404_4710_1_133 j) ec60404_4710_1_1094 (ec60404_4710_1_3852 j)) (ec60404_4710_1_2344 j ec60404_4710_1_84 ec60404_4710_1_365 ec60404_4710_1_640 (ec60404_4710_1_4254 j))) (ec60404_4710_1_773 j)))))) (ec60404_4710_1_4782 j)))))) (ec60404_4710_1_9400 j D R z m T ec60404_4710_1_4273 ec60404_4710_1_3904 Bool.true Bool.false (ec60404_4710_1_9401 j D R z m T ec60404_4710_1_4267 Bool.true (nat_lit 13055999) (ec60404_4710_1_7491 j D R z m T h_2)) (ec60404_4710_1_8691 j D hd R hr z m T))))))))))) (ec60404_4710_1_9327 z m)) (ec60404_4710_1_9329 z m)) (ec60404_4710_1_9362_q847 j D R z genericMarker m genericMarker_1)) (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_9403 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ @Classical.byContradiction (ec60404_4710_1_174 (ec60404_4710_1_5621 j D R m T) (ec60404_4710_1_5448 m)) (ec60404_4710_1_9402 j D hj hd R hr z genericMarker m genericMarker_1 T hT hT')

private theorem ec60404_4710_1_9404_q847_oai :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → ec60404_4710_1_174 (ec60404_4710_1_5649 j D R z m T) (ec60404_4710_1_5457 z m) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ @id (ec60404_4710_1_174 (ec60404_4710_1_5649 j D R z m T) (ec60404_4710_1_5457 z m)) (ec60404_4710_1_9403 j D hj hd R hr z genericMarker m genericMarker_1 T hT hT')

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9404_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9404_q847_oai
